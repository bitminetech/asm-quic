import Expected.QuicShellSendModel

namespace Quic.ShellUDP
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access)
open Quic.Put24.Contract (Profile)

inductive Operand where
  | none
  | frame (rw : Access) (off width : Nat)
  | buffer (rw : Access) (off width : Nat)
  | part (off width : Nat)
  | pushReturn
  | popReturn

def Operand.data (r : Routine) (a : Profile) (p : Key) : Operand → List (Access × Address × Nat)
  | .none => []
  | .frame rw off w => [(rw,plus (p.frame r a) off,w)]
  | .buffer rw off w => [(rw,plus p.arg off,w)]
  | .part off w => [(.read,plus p.list off,w)]
  | .pushReturn => [(.write,p.frame r a-8,8)]
  | .popReturn => [(.read,p.sp,8)]

def cpu (r : Routine) (a : Profile) (p : Key) (off width : Nat) (d : Operand) : Action :=
  .cpu ⟨plus p.entry off,width,d.data r a p⟩

def bridge (p : Key) (t : Stub) (off width : Nat) (load : Bool) : Action :=
  .cpu ⟨plus (t.thunk+p.slide) off,width,
    if load then [(.read,t.slot+p.slide,8)] else []⟩

def trap (p : Key) (off width : Nat) (q : Query) : Action :=
  .native (some ⟨plus p.entry off,width,[]⟩) .kernel q

namespace Send

def beginPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 0 4 (.frame .write 0 16),
     cpu .send .linuxArm p 4 4 .none,
     cpu .send .linuxArm p 8 4 (.frame .write 16 16),
     cpu .send .linuxArm p 12 4 (.frame .write 32 16),
     cpu .send .linuxArm p 16 4 (.frame .write 48 16),
     cpu .send .linuxArm p 20 4 (.frame .write 64 16),
     cpu .send .linuxArm p 24 4 (.frame .write 80 16),
     cpu .send .linuxArm p 28 4 .none,
     cpu .send .linuxArm p 32 4 (.part 8 8),
     cpu .send .linuxArm p 36 4 .none,
     cpu .send .linuxArm p 40 4 (.part 16 8),
     cpu .send .linuxArm p 44 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 0 2 .none,
     cpu .send .linuxRV p 2 2 (.frame .write 0 8),
     cpu .send .linuxRV p 4 2 (.frame .write 8 8),
     cpu .send .linuxRV p 6 2 (.frame .write 16 8),
     cpu .send .linuxRV p 8 2 (.frame .write 24 8),
     cpu .send .linuxRV p 10 2 (.frame .write 32 8),
     cpu .send .linuxRV p 12 2 (.frame .write 40 8),
     cpu .send .linuxRV p 14 2 (.frame .write 48 8),
     cpu .send .linuxRV p 16 2 (.frame .write 56 8),
     cpu .send .linuxRV p 18 2 (.frame .write 64 8),
     cpu .send .linuxRV p 20 2 (.frame .write 72 8),
     cpu .send .linuxRV p 22 2 (.frame .write 80 8),
     cpu .send .linuxRV p 24 2 (.frame .write 88 8),
     cpu .send .linuxRV p 26 2 (.frame .write 96 8),
     cpu .send .linuxRV p 28 2 .none,
     cpu .send .linuxRV p 30 4 (.part 8 8),
     cpu .send .linuxRV p 34 4 .none,
     cpu .send .linuxRV p 38 4 (.part 16 8),
     cpu .send .linuxRV p 42 4 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 0 1 (.frame .write 80 8),
     cpu .send .linuxX86 p 1 1 (.frame .write 72 8),
     cpu .send .linuxX86 p 2 2 (.frame .write 64 8),
     cpu .send .linuxX86 p 4 2 (.frame .write 56 8),
     cpu .send .linuxX86 p 6 2 (.frame .write 48 8),
     cpu .send .linuxX86 p 8 2 (.frame .write 40 8),
     cpu .send .linuxX86 p 10 4 .none,
     cpu .send .linuxX86 p 14 3 .none,
     cpu .send .linuxX86 p 17 4 (.part 8 8),
     cpu .send .linuxX86 p 21 3 .none,
     cpu .send .linuxX86 p 24 4 (.part 16 8),
     cpu .send .linuxX86 p 28 3 .none]
  | .macosArm =>
    [cpu .send .macosArm p 0 4 (.frame .write 0 16),
     cpu .send .macosArm p 4 4 .none,
     cpu .send .macosArm p 8 4 (.frame .write 16 16),
     cpu .send .macosArm p 12 4 (.frame .write 32 16),
     cpu .send .macosArm p 16 4 (.frame .write 48 16),
     cpu .send .macosArm p 20 4 (.frame .write 64 16),
     cpu .send .macosArm p 24 4 (.frame .write 80 16),
     cpu .send .macosArm p 28 4 .none,
     cpu .send .macosArm p 32 4 (.part 8 8),
     cpu .send .macosArm p 36 4 .none,
     cpu .send .macosArm p 40 4 (.part 16 8),
     cpu .send .macosArm p 44 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 0 1 (.frame .write 80 8),
     cpu .send .macosX86 p 1 1 (.frame .write 72 8),
     cpu .send .macosX86 p 2 2 (.frame .write 64 8),
     cpu .send .macosX86 p 4 2 (.frame .write 56 8),
     cpu .send .macosX86 p 6 2 (.frame .write 48 8),
     cpu .send .macosX86 p 8 2 (.frame .write 40 8),
     cpu .send .macosX86 p 10 4 .none,
     cpu .send .macosX86 p 14 3 .none,
     cpu .send .macosX86 p 17 4 (.part 8 8),
     cpu .send .macosX86 p 21 3 .none,
     cpu .send .macosX86 p 24 4 (.part 16 8),
     cpu .send .macosX86 p 28 3 .none]
  | .windowsArm =>
    [cpu .send .windowsArm p 0 4 (.frame .write 0 16),
     cpu .send .windowsArm p 4 4 .none,
     cpu .send .windowsArm p 8 4 (.frame .write 16 16),
     cpu .send .windowsArm p 12 4 (.frame .write 32 16),
     cpu .send .windowsArm p 16 4 (.frame .write 48 16),
     cpu .send .windowsArm p 20 4 (.frame .write 64 16),
     cpu .send .windowsArm p 24 4 (.frame .write 80 16),
     cpu .send .windowsArm p 28 4 .none,
     cpu .send .windowsArm p 32 4 (.part 8 8),
     cpu .send .windowsArm p 36 4 .none,
     cpu .send .windowsArm p 40 4 (.part 16 8),
     cpu .send .windowsArm p 44 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 0 1 (.frame .write 128 8),
     cpu .send .windowsX86 p 1 1 (.frame .write 120 8),
     cpu .send .windowsX86 p 2 2 (.frame .write 112 8),
     cpu .send .windowsX86 p 4 2 (.frame .write 104 8),
     cpu .send .windowsX86 p 6 2 (.frame .write 96 8),
     cpu .send .windowsX86 p 8 2 (.frame .write 88 8),
     cpu .send .windowsX86 p 10 4 .none,
     cpu .send .windowsX86 p 14 3 .none,
     cpu .send .windowsX86 p 17 4 (.part 8 8),
     cpu .send .windowsX86 p 21 3 .none,
     cpu .send .windowsX86 p 24 4 (.part 16 8),
     cpu .send .windowsX86 p 28 3 .none]

def testPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 48 4 .none,
     cpu .send .linuxArm p 52 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 46 4 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 31 3 .none,
     cpu .send .linuxX86 p 34 2 .none]
  | .macosArm =>
    [cpu .send .macosArm p 48 4 .none,
     cpu .send .macosArm p 52 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 31 3 .none,
     cpu .send .macosX86 p 34 2 .none]
  | .windowsArm =>
    [cpu .send .windowsArm p 48 4 .none,
     cpu .send .windowsArm p 52 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 31 3 .none,
     cpu .send .windowsX86 p 34 2 .none]

def headerPlan (p : Key) (off : Nat) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 56 4 .none,
     cpu .send .linuxArm p 60 4 (.part off 8),
     cpu .send .linuxArm p 64 4 .none,
     cpu .send .linuxArm p 68 4 (.part (off+8) 8),
     cpu .send .linuxArm p 72 4 .none,
     cpu .send .linuxArm p 76 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 50 2 .none,
     cpu .send .linuxRV p 52 4 (.part off 8),
     cpu .send .linuxRV p 56 2 .none,
     cpu .send .linuxRV p 58 4 (.part (off+8) 8),
     cpu .send .linuxRV p 62 2 .none,
     cpu .send .linuxRV p 64 4 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 36 3 .none,
     cpu .send .linuxX86 p 39 4 (.part off 8),
     cpu .send .linuxX86 p 43 5 (.part (off+8) 8),
     cpu .send .linuxX86 p 48 2 .none]
  | .macosArm =>
    [cpu .send .macosArm p 56 4 .none,
     cpu .send .macosArm p 60 4 (.part off 8),
     cpu .send .macosArm p 64 4 .none,
     cpu .send .macosArm p 68 4 (.part (off+8) 8),
     cpu .send .macosArm p 72 4 .none,
     cpu .send .macosArm p 76 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 36 3 .none,
     cpu .send .macosX86 p 39 4 (.part off 8),
     cpu .send .macosX86 p 43 5 (.part (off+8) 8),
     cpu .send .macosX86 p 48 2 .none]
  | .windowsArm =>
    [cpu .send .windowsArm p 56 4 .none,
     cpu .send .windowsArm p 60 4 (.part off 8),
     cpu .send .windowsArm p 64 4 .none,
     cpu .send .windowsArm p 68 4 (.part (off+8) 8),
     cpu .send .windowsArm p 72 4 .none,
     cpu .send .windowsArm p 76 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 36 3 .none,
     cpu .send .windowsX86 p 39 4 (.part off 8),
     cpu .send .windowsX86 p 43 5 (.part (off+8) 8),
     cpu .send .windowsX86 p 48 2 .none]

def socketPlan (p : Key) (off : Nat) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 80 4 (.part (off+16) 8),
     cpu .send .linuxArm p 84 4 (.buffer .read 8 8),
     cpu .send .linuxArm p 88 4 .none,
     cpu .send .linuxArm p 92 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 68 4 (.part (off+16) 8),
     cpu .send .linuxRV p 72 4 (.buffer .read 8 8),
     cpu .send .linuxRV p 76 4 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 50 4 (.part (off+16) 8),
     cpu .send .linuxX86 p 54 4 (.buffer .read 8 8),
     cpu .send .linuxX86 p 58 2 .none]
  | .macosArm =>
    [cpu .send .macosArm p 80 4 (.part (off+16) 8),
     cpu .send .macosArm p 84 4 (.buffer .read 8 8),
     cpu .send .macosArm p 88 4 .none,
     cpu .send .macosArm p 92 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 50 4 (.part (off+16) 8),
     cpu .send .macosX86 p 54 4 (.buffer .read 8 8),
     cpu .send .macosX86 p 58 2 .none]
  | .windowsArm =>
    [cpu .send .windowsArm p 80 4 (.part (off+16) 8),
     cpu .send .windowsArm p 84 4 (.buffer .read 8 8),
     cpu .send .windowsArm p 88 4 .none,
     cpu .send .windowsArm p 92 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 50 4 (.part (off+16) 8),
     cpu .send .windowsX86 p 54 4 (.buffer .read 8 8),
     cpu .send .windowsX86 p 58 2 .none]

def encodePlan (p : Key) (i : Nat) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 96 4 .none,
     cpu .send .linuxArm p 100 4 .none,
     cpu .send .linuxArm p 104 4 (.buffer .read (16+40*i) 8),
     cpu .send .linuxArm p 108 4 .none,
     cpu .send .linuxArm p 112 4 .none,
     cpu .send .linuxArm p 116 4 .none,
     cpu .send .linuxArm p 120 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 80 4 .none,
     cpu .send .linuxRV p 84 4 .none,
     cpu .send .linuxRV p 88 2 .none,
     cpu .send .linuxRV p 90 4 (.buffer .read (16+40*i) 8),
     cpu .send .linuxRV p 94 4 .none,
     cpu .send .linuxRV p 98 2 .none,
     cpu .send .linuxRV p 100 2 .none,
     cpu .send .linuxRV p 102 4 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 60 4 .none,
     cpu .send .linuxX86 p 64 5 (.buffer .read (16+40*i) 8),
     cpu .send .linuxX86 p 69 4 .none,
     cpu .send .linuxX86 p 73 4 .none,
     cpu .send .linuxX86 p 77 5 .none,
     cpu .send .linuxX86 p 82 5 .pushReturn]
  | .macosArm =>
    [cpu .send .macosArm p 96 4 .none,
     cpu .send .macosArm p 100 4 .none,
     cpu .send .macosArm p 104 4 (.buffer .read (16+40*i) 8),
     cpu .send .macosArm p 108 4 .none,
     cpu .send .macosArm p 112 4 .none,
     cpu .send .macosArm p 116 4 .none,
     cpu .send .macosArm p 120 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 60 4 .none,
     cpu .send .macosX86 p 64 5 (.buffer .read (16+40*i) 8),
     cpu .send .macosX86 p 69 4 .none,
     cpu .send .macosX86 p 73 4 .none,
     cpu .send .macosX86 p 77 5 .none,
     cpu .send .macosX86 p 82 5 .pushReturn]
  | .windowsArm =>
    [cpu .send .windowsArm p 96 4 .none,
     cpu .send .windowsArm p 100 4 .none,
     cpu .send .windowsArm p 104 4 (.buffer .read (16+40*i) 8),
     cpu .send .windowsArm p 108 4 .none,
     cpu .send .windowsArm p 112 4 .none,
     cpu .send .windowsArm p 116 4 .none,
     cpu .send .windowsArm p 120 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 60 4 .none,
     cpu .send .windowsX86 p 64 5 (.buffer .read (16+40*i) 8),
     cpu .send .windowsX86 p 69 4 .none,
     cpu .send .windowsX86 p 73 5 .none,
     cpu .send .windowsX86 p 78 5 .none,
     cpu .send .windowsX86 p 83 5 .pushReturn]

def payloadPlan (p : Key) (off : Nat) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 124 4 (.frame .read 128 8),
     cpu .send .linuxArm p 128 4 .none,
     cpu .send .linuxArm p 132 4 .none,
     cpu .send .linuxArm p 136 4 (.part (off+56) 8),
     cpu .send .linuxArm p 140 4 .none,
     cpu .send .linuxArm p 144 4 .none,
     cpu .send .linuxArm p 148 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 106 2 (.frame .read 144 8),
     cpu .send .linuxRV p 108 2 .none,
     cpu .send .linuxRV p 110 4 .none,
     cpu .send .linuxRV p 114 4 (.part (off+56) 8),
     cpu .send .linuxRV p 118 4 .none,
     cpu .send .linuxRV p 122 2 .none,
     cpu .send .linuxRV p 124 4 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 87 5 (.frame .read 32 8),
     cpu .send .linuxX86 p 92 3 .none,
     cpu .send .linuxX86 p 95 4 .none,
     cpu .send .linuxX86 p 99 4 (.part (off+56) 8),
     cpu .send .linuxX86 p 103 6 .none,
     cpu .send .linuxX86 p 109 4 .none,
     cpu .send .linuxX86 p 113 5 .none]
  | .macosArm =>
    [cpu .send .macosArm p 124 4 (.frame .read 128 8),
     cpu .send .macosArm p 128 4 .none,
     cpu .send .macosArm p 132 4 .none,
     cpu .send .macosArm p 136 4 (.part (off+56) 8),
     cpu .send .macosArm p 140 4 .none,
     cpu .send .macosArm p 144 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 87 5 (.frame .read 32 4),
     cpu .send .macosX86 p 92 3 .none,
     cpu .send .macosX86 p 95 4 .none,
     cpu .send .macosX86 p 99 4 (.part (off+56) 8),
     cpu .send .macosX86 p 103 5 .none,
     cpu .send .macosX86 p 108 4 .none]
  | .windowsArm =>
    [cpu .send .windowsArm p 124 4 (.frame .read 128 8),
     cpu .send .windowsArm p 128 4 .none,
     cpu .send .windowsArm p 132 4 .none,
     cpu .send .windowsArm p 136 4 (.part (off+56) 8),
     cpu .send .windowsArm p 140 4 .none,
     cpu .send .windowsArm p 144 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 88 5 .none,
     cpu .send .windowsX86 p 93 5 (.frame .write 32 8),
     cpu .send .windowsX86 p 98 3 .none,
     cpu .send .windowsX86 p 101 4 .none,
     cpu .send .windowsX86 p 105 4 (.part (off+56) 8),
     cpu .send .windowsX86 p 109 3 .none]

def providerPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [trap p 152 4 q]
  | .linuxRV =>
    [trap p 128 4 q]
  | .linuxX86 =>
    [trap p 118 2 q]
  | .macosArm =>
    [cpu .send .macosArm p 148 4 .none,
     bridge p ⟨0x10001c5b0,[0x70,0x00,0x00,0x90,0x10,0x42,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028080⟩ 0 4 false,
     bridge p ⟨0x10001c5b0,[0x70,0x00,0x00,0x90,0x10,0x42,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028080⟩ 4 4 true,
     bridge p ⟨0x10001c5b0,[0x70,0x00,0x00,0x90,0x10,0x42,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028080⟩ 8 4 false,
     .native none .first q]
  | .macosX86 =>
    [cpu .send .macosX86 p 112 5 .pushReturn,
     bridge p ⟨0x10001eaa8,[0xff,0x25,0xd2,0x75,0x00,0x00],0x100026080⟩ 0 6 true,
     .native none .first q]
  | .windowsArm =>
    [cpu .send .windowsArm p 148 4 .none,
     bridge p ⟨0x14001dd34,[0x10,0x00,0x00,0xb0,0x10,0x1e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec38⟩ 0 4 false,
     bridge p ⟨0x14001dd34,[0x10,0x00,0x00,0xb0,0x10,0x1e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec38⟩ 4 4 true,
     bridge p ⟨0x14001dd34,[0x10,0x00,0x00,0xb0,0x10,0x1e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec38⟩ 8 4 false,
     .native none .first q]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 112 5 .pushReturn,
     bridge p ⟨0x1400206a0,[0xff,0x25,0x2a,0x15,0x00,0x00],0x140021bd0⟩ 0 6 true,
     .native none .first q]

def backPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 156 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 132 2 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 120 2 .none]
  | .macosArm =>
    [cpu .send .macosArm p 152 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 117 2 .none]
  | .windowsArm =>
    [cpu .send .windowsArm p 152 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 117 2 .none]

def finishPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .send .linuxArm p 160 4 .none,
     cpu .send .linuxArm p 164 4 (.frame .read 80 16),
     cpu .send .linuxArm p 168 4 (.frame .read 64 16),
     cpu .send .linuxArm p 172 4 (.frame .read 48 16),
     cpu .send .linuxArm p 176 4 (.frame .read 32 16),
     cpu .send .linuxArm p 180 4 (.frame .read 16 16),
     cpu .send .linuxArm p 184 4 (.frame .read 0 16),
     cpu .send .linuxArm p 188 4 .none]
  | .linuxRV =>
    [cpu .send .linuxRV p 134 2 .none,
     cpu .send .linuxRV p 136 2 (.frame .read 0 8),
     cpu .send .linuxRV p 138 2 (.frame .read 8 8),
     cpu .send .linuxRV p 140 2 (.frame .read 16 8),
     cpu .send .linuxRV p 142 2 (.frame .read 24 8),
     cpu .send .linuxRV p 144 2 (.frame .read 32 8),
     cpu .send .linuxRV p 146 2 (.frame .read 40 8),
     cpu .send .linuxRV p 148 2 (.frame .read 48 8),
     cpu .send .linuxRV p 150 2 (.frame .read 56 8),
     cpu .send .linuxRV p 152 2 (.frame .read 64 8),
     cpu .send .linuxRV p 154 2 (.frame .read 72 8),
     cpu .send .linuxRV p 156 2 (.frame .read 80 8),
     cpu .send .linuxRV p 158 2 (.frame .read 88 8),
     cpu .send .linuxRV p 160 2 (.frame .read 96 8),
     cpu .send .linuxRV p 162 2 .none,
     cpu .send .linuxRV p 164 2 .none]
  | .linuxX86 =>
    [cpu .send .linuxX86 p 122 5 .none,
     cpu .send .linuxX86 p 127 4 .none,
     cpu .send .linuxX86 p 131 2 (.frame .read 40 8),
     cpu .send .linuxX86 p 133 2 (.frame .read 48 8),
     cpu .send .linuxX86 p 135 2 (.frame .read 56 8),
     cpu .send .linuxX86 p 137 2 (.frame .read 64 8),
     cpu .send .linuxX86 p 139 1 (.frame .read 72 8),
     cpu .send .linuxX86 p 140 1 (.frame .read 80 8),
     cpu .send .linuxX86 p 141 1 .popReturn]
  | .macosArm =>
    [cpu .send .macosArm p 156 4 .none,
     cpu .send .macosArm p 160 4 (.frame .read 80 16),
     cpu .send .macosArm p 164 4 (.frame .read 64 16),
     cpu .send .macosArm p 168 4 (.frame .read 48 16),
     cpu .send .macosArm p 172 4 (.frame .read 32 16),
     cpu .send .macosArm p 176 4 (.frame .read 16 16),
     cpu .send .macosArm p 180 4 (.frame .read 0 16),
     cpu .send .macosArm p 184 4 .none]
  | .macosX86 =>
    [cpu .send .macosX86 p 119 5 .none,
     cpu .send .macosX86 p 124 4 .none,
     cpu .send .macosX86 p 128 2 (.frame .read 40 8),
     cpu .send .macosX86 p 130 2 (.frame .read 48 8),
     cpu .send .macosX86 p 132 2 (.frame .read 56 8),
     cpu .send .macosX86 p 134 2 (.frame .read 64 8),
     cpu .send .macosX86 p 136 1 (.frame .read 72 8),
     cpu .send .macosX86 p 137 1 (.frame .read 80 8),
     cpu .send .macosX86 p 138 1 .popReturn]
  | .windowsArm =>
    [cpu .send .windowsArm p 156 4 .none,
     cpu .send .windowsArm p 160 4 (.frame .read 80 16),
     cpu .send .windowsArm p 164 4 (.frame .read 64 16),
     cpu .send .windowsArm p 168 4 (.frame .read 48 16),
     cpu .send .windowsArm p 172 4 (.frame .read 32 16),
     cpu .send .windowsArm p 176 4 (.frame .read 16 16),
     cpu .send .windowsArm p 180 4 (.frame .read 0 16),
     cpu .send .windowsArm p 184 4 .none]
  | .windowsX86 =>
    [cpu .send .windowsX86 p 119 5 .none,
     cpu .send .windowsX86 p 124 4 .none,
     cpu .send .windowsX86 p 128 2 (.frame .read 88 8),
     cpu .send .windowsX86 p 130 2 (.frame .read 96 8),
     cpu .send .windowsX86 p 132 2 (.frame .read 104 8),
     cpu .send .windowsX86 p 134 2 (.frame .read 112 8),
     cpu .send .windowsX86 p 136 1 (.frame .read 120 8),
     cpu .send .windowsX86 p 137 1 (.frame .read 128 8),
     cpu .send .windowsX86 p 138 1 .popReturn]

def iteration (a : Profile) (p : Key) (off : Nat) (choice : Choice) : List Action :=
  testPlan p a ++ headerPlan p off a ++ match choice with
    | .skip => []
    | .unknown => socketPlan p off a
    | .transmit i family req =>
      socketPlan p off a ++ encodePlan p i a ++ [.native none .adapter (.encode off family)] ++
        payloadPlan p off a ++ providerPlan p (.sendto off req) a ++ backPlan p a

def loop (a : Profile) (p : Key) : Nat → List (Nat × Choice) → List Action
  | _, [] => testPlan p a ++ finishPlan p a
  | off, (n,c) :: rs => iteration a p off c ++ loop a p (off+n) rs

def plan (a : Profile) (p : Key) (off : Nat) (rs : List (Nat × Choice)) :=
  beginPlan p a ++ loop a p off rs

end Send
end Quic.ShellUDP
