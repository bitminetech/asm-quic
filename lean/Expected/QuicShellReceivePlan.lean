import Expected.QuicShellReceiveModel

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access)
open Quic.Put24.Contract (Profile)

inductive Operand where
  | none
  | frame (rw : Access) (off width : Nat)
  | buffer (rw : Access) (off width : Nat)
  | part (off width : Nat)
  | store (off width : Nat)
  | update
  | pushReturn
  | popReturn

def Operand.data (r : Routine) (a : Profile) (p : Key) : Operand → List (Access × Address × Nat)
  | .none => []
  | .frame rw off w => [(rw,plus (p.frame r a) off,w)]
  | .buffer rw off w => [(rw,plus p.arg off,w)]
  | .part off w => [(.read,plus p.list off,w)]
  | .store off w => [(.write,plus p.list off,w)]
  | .update => [(.read,p.list+16,8),(.write,p.list+16,8)]
  | .pushReturn => [(.write,p.frame r a-8,8)]
  | .popReturn => [(.read,p.sp,8)]

def cpu (r : Routine) (a : Profile) (p : Key) (off width : Nat) (d : Operand) : Action :=
  .cpu ⟨plus p.entry off,width,d.data r a p⟩

def bridge (p : Key) (t : Stub) (off width : Nat) (load : Bool) : Action :=
  .cpu ⟨plus (t.thunk+p.slide) off,width,
    if load then [(.read,t.slot+p.slide,8)] else []⟩

def trap (p : Key) (off width : Nat) (q : Query) : Action :=
  .native (some ⟨plus p.entry off,width,[]⟩) .kernel q


def beginPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 0 4 (.frame .write 0 16),
     cpu .receive .linuxArm p 4 4 .none,
     cpu .receive .linuxArm p 8 4 (.frame .write 16 16),
     cpu .receive .linuxArm p 12 4 (.frame .write 32 16),
     cpu .receive .linuxArm p 16 4 (.frame .write 48 16),
     cpu .receive .linuxArm p 20 4 (.frame .write 64 16),
     cpu .receive .linuxArm p 24 4 (.frame .write 80 16),
     cpu .receive .linuxArm p 28 4 .none,
     cpu .receive .linuxArm p 32 4 .none,
     cpu .receive .linuxArm p 36 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 0 2 .none,
     cpu .receive .linuxRV p 2 2 (.frame .write 0 8),
     cpu .receive .linuxRV p 4 2 (.frame .write 8 8),
     cpu .receive .linuxRV p 6 2 (.frame .write 16 8),
     cpu .receive .linuxRV p 8 2 (.frame .write 24 8),
     cpu .receive .linuxRV p 10 2 (.frame .write 32 8),
     cpu .receive .linuxRV p 12 2 (.frame .write 40 8),
     cpu .receive .linuxRV p 14 2 (.frame .write 48 8),
     cpu .receive .linuxRV p 16 2 (.frame .write 56 8),
     cpu .receive .linuxRV p 18 2 (.frame .write 64 8),
     cpu .receive .linuxRV p 20 2 (.frame .write 72 8),
     cpu .receive .linuxRV p 22 2 (.frame .write 80 8),
     cpu .receive .linuxRV p 24 2 (.frame .write 88 8),
     cpu .receive .linuxRV p 26 2 (.frame .write 96 8),
     cpu .receive .linuxRV p 28 2 .none,
     cpu .receive .linuxRV p 30 2 .none,
     cpu .receive .linuxRV p 32 2 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 0 1 (.frame .write 80 8),
     cpu .receive .linuxX86 p 1 1 (.frame .write 72 8),
     cpu .receive .linuxX86 p 2 2 (.frame .write 64 8),
     cpu .receive .linuxX86 p 4 2 (.frame .write 56 8),
     cpu .receive .linuxX86 p 6 2 (.frame .write 48 8),
     cpu .receive .linuxX86 p 8 2 (.frame .write 40 8),
     cpu .receive .linuxX86 p 10 4 .none,
     cpu .receive .linuxX86 p 14 3 .none,
     cpu .receive .linuxX86 p 17 3 .none,
     cpu .receive .linuxX86 p 20 3 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 0 4 (.frame .write 0 16),
     cpu .receive .macosArm p 4 4 .none,
     cpu .receive .macosArm p 8 4 (.frame .write 16 16),
     cpu .receive .macosArm p 12 4 (.frame .write 32 16),
     cpu .receive .macosArm p 16 4 (.frame .write 48 16),
     cpu .receive .macosArm p 20 4 (.frame .write 64 16),
     cpu .receive .macosArm p 24 4 (.frame .write 80 16),
     cpu .receive .macosArm p 28 4 .none,
     cpu .receive .macosArm p 32 4 .none,
     cpu .receive .macosArm p 36 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 0 1 (.frame .write 80 8),
     cpu .receive .macosX86 p 1 1 (.frame .write 72 8),
     cpu .receive .macosX86 p 2 2 (.frame .write 64 8),
     cpu .receive .macosX86 p 4 2 (.frame .write 56 8),
     cpu .receive .macosX86 p 6 2 (.frame .write 48 8),
     cpu .receive .macosX86 p 8 2 (.frame .write 40 8),
     cpu .receive .macosX86 p 10 4 .none,
     cpu .receive .macosX86 p 14 3 .none,
     cpu .receive .macosX86 p 17 3 .none,
     cpu .receive .macosX86 p 20 3 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 0 4 (.frame .write 0 16),
     cpu .receive .windowsArm p 4 4 .none,
     cpu .receive .windowsArm p 8 4 (.frame .write 16 16),
     cpu .receive .windowsArm p 12 4 (.frame .write 32 16),
     cpu .receive .windowsArm p 16 4 (.frame .write 48 16),
     cpu .receive .windowsArm p 20 4 (.frame .write 64 16),
     cpu .receive .windowsArm p 24 4 (.frame .write 80 16),
     cpu .receive .windowsArm p 28 4 .none,
     cpu .receive .windowsArm p 32 4 .none,
     cpu .receive .windowsArm p 36 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 0 1 (.frame .write 128 8),
     cpu .receive .windowsX86 p 1 1 (.frame .write 120 8),
     cpu .receive .windowsX86 p 2 2 (.frame .write 112 8),
     cpu .receive .windowsX86 p 4 2 (.frame .write 104 8),
     cpu .receive .windowsX86 p 6 2 (.frame .write 96 8),
     cpu .receive .windowsX86 p 8 2 (.frame .write 88 8),
     cpu .receive .windowsX86 p 10 4 .none,
     cpu .receive .windowsX86 p 14 3 .none,
     cpu .receive .windowsX86 p 17 3 .none,
     cpu .receive .windowsX86 p 20 3 .none]

def testPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 40 4 (.buffer .read 8 8),
     cpu .receive .linuxArm p 44 4 .none,
     cpu .receive .linuxArm p 48 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 34 4 (.buffer .read 8 8),
     cpu .receive .linuxRV p 38 4 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 23 4 (.buffer .read 8 8),
     cpu .receive .linuxX86 p 27 6 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 40 4 (.buffer .read 8 8),
     cpu .receive .macosArm p 44 4 .none,
     cpu .receive .macosArm p 48 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 23 4 (.buffer .read 8 8),
     cpu .receive .macosX86 p 27 6 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 40 4 (.buffer .read 8 8),
     cpu .receive .windowsArm p 44 4 .none,
     cpu .receive .windowsArm p 48 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 23 4 (.buffer .read 8 8),
     cpu .receive .windowsX86 p 27 6 .none]

def selectPlan (p : Key) (i : Nat) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 52 4 .none,
     cpu .receive .linuxArm p 56 4 .none,
     cpu .receive .linuxArm p 60 4 (.buffer .read (16+40*i) 8)]
  | .linuxRV =>
    [cpu .receive .linuxRV p 42 4 .none,
     cpu .receive .linuxRV p 46 4 .none,
     cpu .receive .linuxRV p 50 2 .none,
     cpu .receive .linuxRV p 52 4 (.buffer .read (16+40*i) 8)]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 33 4 .none,
     cpu .receive .linuxX86 p 37 5 (.buffer .read (16+40*i) 8)]
  | .macosArm =>
    [cpu .receive .macosArm p 52 4 .none,
     cpu .receive .macosArm p 56 4 .none,
     cpu .receive .macosArm p 60 4 (.buffer .read (16+40*i) 8)]
  | .macosX86 =>
    [cpu .receive .macosX86 p 33 4 .none,
     cpu .receive .macosX86 p 37 5 (.buffer .read (16+40*i) 8)]
  | .windowsArm =>
    [cpu .receive .windowsArm p 52 4 .none,
     cpu .receive .windowsArm p 56 4 .none,
     cpu .receive .windowsArm p 60 4 (.buffer .read (16+40*i) 8)]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 33 4 .none,
     cpu .receive .windowsX86 p 37 5 (.buffer .read (16+40*i) 8)]

def roomPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 64 4 (.part 0 8),
     cpu .receive .linuxArm p 68 4 (.part 16 8),
     cpu .receive .linuxArm p 72 4 (.part 8 8),
     cpu .receive .linuxArm p 76 4 .none,
     cpu .receive .linuxArm p 80 4 .none,
     cpu .receive .linuxArm p 84 4 .none,
     cpu .receive .linuxArm p 88 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 56 4 (.part 0 8),
     cpu .receive .linuxRV p 60 4 (.part 16 8),
     cpu .receive .linuxRV p 64 4 (.part 8 8),
     cpu .receive .linuxRV p 68 2 .none,
     cpu .receive .linuxRV p 70 4 .none,
     cpu .receive .linuxRV p 74 2 .none,
     cpu .receive .linuxRV p 76 4 .none,
     cpu .receive .linuxRV p 80 4 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 42 4 (.part 0 8),
     cpu .receive .linuxX86 p 46 4 (.part 16 8),
     cpu .receive .linuxX86 p 50 4 (.part 8 8),
     cpu .receive .linuxX86 p 54 3 .none,
     cpu .receive .linuxX86 p 57 6 .none,
     cpu .receive .linuxX86 p 63 2 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 64 4 (.part 0 8),
     cpu .receive .macosArm p 68 4 (.part 16 8),
     cpu .receive .macosArm p 72 4 (.part 8 8),
     cpu .receive .macosArm p 76 4 .none,
     cpu .receive .macosArm p 80 4 .none,
     cpu .receive .macosArm p 84 4 .none,
     cpu .receive .macosArm p 88 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 42 4 (.part 0 8),
     cpu .receive .macosX86 p 46 4 (.part 16 8),
     cpu .receive .macosX86 p 50 4 (.part 8 8),
     cpu .receive .macosX86 p 54 3 .none,
     cpu .receive .macosX86 p 57 6 .none,
     cpu .receive .macosX86 p 63 2 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 64 4 (.part 0 8),
     cpu .receive .windowsArm p 68 4 (.part 16 8),
     cpu .receive .windowsArm p 72 4 (.part 8 8),
     cpu .receive .windowsArm p 76 4 .none,
     cpu .receive .windowsArm p 80 4 .none,
     cpu .receive .windowsArm p 84 4 .none,
     cpu .receive .windowsArm p 88 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 42 4 (.part 0 8),
     cpu .receive .windowsX86 p 46 4 (.part 16 8),
     cpu .receive .windowsX86 p 50 4 (.part 8 8),
     cpu .receive .windowsX86 p 54 3 .none,
     cpu .receive .windowsX86 p 57 6 .none,
     cpu .receive .windowsX86 p 63 2 .none]

def preparePlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 92 4 .none,
     cpu .receive .linuxArm p 96 4 .none,
     cpu .receive .linuxArm p 100 4 .none,
     cpu .receive .linuxArm p 104 4 (.frame .write 128 4),
     cpu .receive .linuxArm p 108 4 .none,
     cpu .receive .linuxArm p 112 4 .none,
     cpu .receive .linuxArm p 116 4 .none,
     cpu .receive .linuxArm p 120 4 .none,
     cpu .receive .linuxArm p 124 4 .none,
     cpu .receive .linuxArm p 128 4 .none,
     cpu .receive .linuxArm p 132 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 84 2 .none,
     cpu .receive .linuxRV p 86 4 .none,
     cpu .receive .linuxRV p 90 2 (.frame .write 144 4),
     cpu .receive .linuxRV p 92 2 .none,
     cpu .receive .linuxRV p 94 4 .none,
     cpu .receive .linuxRV p 98 2 .none,
     cpu .receive .linuxRV p 100 2 .none,
     cpu .receive .linuxRV p 102 4 .none,
     cpu .receive .linuxRV p 106 2 .none,
     cpu .receive .linuxRV p 108 2 .none,
     cpu .receive .linuxRV p 110 4 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 65 5 .none,
     cpu .receive .linuxX86 p 70 8 (.frame .write 32 4),
     cpu .receive .linuxX86 p 78 3 .none,
     cpu .receive .linuxX86 p 81 4 .none,
     cpu .receive .linuxX86 p 85 5 .none,
     cpu .receive .linuxX86 p 90 6 .none,
     cpu .receive .linuxX86 p 96 4 .none,
     cpu .receive .linuxX86 p 100 5 .none,
     cpu .receive .linuxX86 p 105 5 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 92 4 .none,
     cpu .receive .macosArm p 96 4 .none,
     cpu .receive .macosArm p 100 4 .none,
     cpu .receive .macosArm p 104 4 (.frame .write 128 4),
     cpu .receive .macosArm p 108 4 .none,
     cpu .receive .macosArm p 112 4 .none,
     cpu .receive .macosArm p 116 4 .none,
     cpu .receive .macosArm p 120 4 .none,
     cpu .receive .macosArm p 124 4 .none,
     cpu .receive .macosArm p 128 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 65 5 .none,
     cpu .receive .macosX86 p 70 8 (.frame .write 32 4),
     cpu .receive .macosX86 p 78 3 .none,
     cpu .receive .macosX86 p 81 4 .none,
     cpu .receive .macosX86 p 85 5 .none,
     cpu .receive .macosX86 p 90 5 .none,
     cpu .receive .macosX86 p 95 4 .none,
     cpu .receive .macosX86 p 99 5 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 92 4 .none,
     cpu .receive .windowsArm p 96 4 .none,
     cpu .receive .windowsArm p 100 4 .none,
     cpu .receive .windowsArm p 104 4 (.frame .write 128 4),
     cpu .receive .windowsArm p 108 4 .none,
     cpu .receive .windowsArm p 112 4 .none,
     cpu .receive .windowsArm p 116 4 .none,
     cpu .receive .windowsArm p 120 4 .none,
     cpu .receive .windowsArm p 124 4 .none,
     cpu .receive .windowsArm p 128 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 65 5 .none,
     cpu .receive .windowsX86 p 70 8 (.frame .write 80 4),
     cpu .receive .windowsX86 p 78 3 .none,
     cpu .receive .windowsX86 p 81 4 .none,
     cpu .receive .windowsX86 p 85 6 .none,
     cpu .receive .windowsX86 p 91 3 .none,
     cpu .receive .windowsX86 p 94 5 .none,
     cpu .receive .windowsX86 p 99 5 (.frame .write 32 8),
     cpu .receive .windowsX86 p 104 5 .none,
     cpu .receive .windowsX86 p 109 5 (.frame .write 40 8)]

def providerPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [trap p 136 4 q]
  | .linuxRV =>
    [trap p 114 4 q]
  | .linuxX86 =>
    [trap p 110 2 q]
  | .macosArm =>
    [cpu .receive .macosArm p 132 4 .none,
     bridge p ⟨0x10001c5a4,[0x70,0x00,0x00,0x90,0x10,0x3e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028078⟩ 0 4 false,
     bridge p ⟨0x10001c5a4,[0x70,0x00,0x00,0x90,0x10,0x3e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028078⟩ 4 4 true,
     bridge p ⟨0x10001c5a4,[0x70,0x00,0x00,0x90,0x10,0x3e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028078⟩ 8 4 false,
     .native none .first q]
  | .macosX86 =>
    [cpu .receive .macosX86 p 104 5 .pushReturn,
     bridge p ⟨0x10001eaa2,[0xff,0x25,0xd0,0x75,0x00,0x00],0x100026078⟩ 0 6 true,
     .native none .first q]
  | .windowsArm =>
    [cpu .receive .windowsArm p 132 4 .none,
     bridge p ⟨0x14001dd40,[0x10,0x00,0x00,0xb0,0x10,0x1a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec30⟩ 0 4 false,
     bridge p ⟨0x14001dd40,[0x10,0x00,0x00,0xb0,0x10,0x1a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec30⟩ 4 4 true,
     bridge p ⟨0x14001dd40,[0x10,0x00,0x00,0xb0,0x10,0x1a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec30⟩ 8 4 false,
     .native none .first q]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 114 5 .pushReturn,
     bridge p ⟨0x1400206b0,[0xff,0x25,0x12,0x15,0x00,0x00],0x140021bc8⟩ 0 6 true,
     .native none .first q]

def resultPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 140 4 .none,
     cpu .receive .linuxArm p 144 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 118 2 .none,
     cpu .receive .linuxRV p 120 2 .none,
     cpu .receive .linuxRV p 122 4 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 112 6 .none,
     cpu .receive .linuxX86 p 118 2 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 136 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 109 3 .none,
     cpu .receive .macosX86 p 112 2 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 136 4 .none,
     cpu .receive .windowsArm p 140 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 119 3 .none,
     cpu .receive .windowsX86 p 122 2 .none]

def publishPlan (p : Key) (off : Nat) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 148 4 (.store (off+56) 8),
     cpu .receive .linuxArm p 152 4 .none,
     cpu .receive .linuxArm p 156 4 .none,
     cpu .receive .linuxArm p 160 4 (.store off 8),
     cpu .receive .linuxArm p 164 4 .none,
     cpu .receive .linuxArm p 168 4 (.store (off+8) 8),
     cpu .receive .linuxArm p 172 4 (.store (off+16) 8),
     cpu .receive .linuxArm p 176 4 (.part 16 8),
     cpu .receive .linuxArm p 180 4 .none,
     cpu .receive .linuxArm p 184 4 (.store 16 8),
     cpu .receive .linuxArm p 188 4 .none,
     cpu .receive .linuxArm p 192 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 126 4 (.store (off+56) 8),
     cpu .receive .linuxRV p 130 4 .none,
     cpu .receive .linuxRV p 134 4 .none,
     cpu .receive .linuxRV p 138 4 (.store off 8),
     cpu .receive .linuxRV p 142 2 .none,
     cpu .receive .linuxRV p 144 4 (.store (off+8) 8),
     cpu .receive .linuxRV p 148 4 (.store (off+16) 8),
     cpu .receive .linuxRV p 152 4 (.part 16 8),
     cpu .receive .linuxRV p 156 2 .none,
     cpu .receive .linuxRV p 158 4 (.store 16 8),
     cpu .receive .linuxRV p 162 4 .none,
     cpu .receive .linuxRV p 166 2 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 120 4 (.store (off+56) 8),
     cpu .receive .linuxX86 p 124 4 .none,
     cpu .receive .linuxX86 p 128 4 .none,
     cpu .receive .linuxX86 p 132 3 (.store off 8),
     cpu .receive .linuxX86 p 135 8 (.store (off+8) 8),
     cpu .receive .linuxX86 p 143 4 (.store (off+16) 8),
     cpu .receive .linuxX86 p 147 4 .update,
     cpu .receive .linuxX86 p 151 4 .none,
     cpu .receive .linuxX86 p 155 4 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 140 4 (.store (off+56) 8),
     cpu .receive .macosArm p 144 4 .none,
     cpu .receive .macosArm p 148 4 .none,
     cpu .receive .macosArm p 152 4 (.store off 8),
     cpu .receive .macosArm p 156 4 .none,
     cpu .receive .macosArm p 160 4 (.store (off+8) 8),
     cpu .receive .macosArm p 164 4 (.store (off+16) 8),
     cpu .receive .macosArm p 168 4 (.part 16 8),
     cpu .receive .macosArm p 172 4 .none,
     cpu .receive .macosArm p 176 4 (.store 16 8),
     cpu .receive .macosArm p 180 4 .none,
     cpu .receive .macosArm p 184 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 114 4 (.store (off+56) 8),
     cpu .receive .macosX86 p 118 4 .none,
     cpu .receive .macosX86 p 122 4 .none,
     cpu .receive .macosX86 p 126 3 (.store off 8),
     cpu .receive .macosX86 p 129 8 (.store (off+8) 8),
     cpu .receive .macosX86 p 137 4 (.store (off+16) 8),
     cpu .receive .macosX86 p 141 4 .update,
     cpu .receive .macosX86 p 145 4 .none,
     cpu .receive .macosX86 p 149 4 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 144 4 .none,
     cpu .receive .windowsArm p 148 4 (.store (off+56) 8),
     cpu .receive .windowsArm p 152 4 .none,
     cpu .receive .windowsArm p 156 4 .none,
     cpu .receive .windowsArm p 160 4 (.store off 8),
     cpu .receive .windowsArm p 164 4 .none,
     cpu .receive .windowsArm p 168 4 (.store (off+8) 8),
     cpu .receive .windowsArm p 172 4 (.store (off+16) 8),
     cpu .receive .windowsArm p 176 4 (.part 16 8),
     cpu .receive .windowsArm p 180 4 .none,
     cpu .receive .windowsArm p 184 4 (.store 16 8),
     cpu .receive .windowsArm p 188 4 .none,
     cpu .receive .windowsArm p 192 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 124 2 .none,
     cpu .receive .windowsX86 p 126 4 (.store (off+56) 8),
     cpu .receive .windowsX86 p 130 4 .none,
     cpu .receive .windowsX86 p 134 4 .none,
     cpu .receive .windowsX86 p 138 3 (.store off 8),
     cpu .receive .windowsX86 p 141 8 (.store (off+8) 8),
     cpu .receive .windowsX86 p 149 4 (.store (off+16) 8),
     cpu .receive .windowsX86 p 153 4 .update,
     cpu .receive .windowsX86 p 157 4 .none,
     cpu .receive .windowsX86 p 161 5 .none]

def decodePlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 196 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 168 4 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 159 5 .pushReturn]
  | .macosArm =>
    [cpu .receive .macosArm p 188 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 153 5 .pushReturn]
  | .windowsArm =>
    [cpu .receive .windowsArm p 196 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 166 5 .pushReturn]

def backPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 200 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 172 2 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 164 2 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 192 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 158 2 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 200 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 171 5 .none]

def failedPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 204 4 .none,
     cpu .receive .linuxArm p 208 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 174 2 .none,
     cpu .receive .linuxRV p 176 2 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 166 3 .none,
     cpu .receive .linuxX86 p 169 5 .none]
  | .macosArm =>
    [cpu .receive .macosArm p 196 4 .none,
     cpu .receive .macosArm p 200 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 160 3 .none,
     cpu .receive .macosX86 p 163 5 .none]
  | .windowsArm =>
    [cpu .receive .windowsArm p 204 4 .none,
     cpu .receive .windowsArm p 208 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 176 3 .none,
     cpu .receive .windowsX86 p 179 5 .none]

def finishPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .receive .linuxArm p 212 4 .none,
     cpu .receive .linuxArm p 216 4 (.frame .read 80 16),
     cpu .receive .linuxArm p 220 4 (.frame .read 64 16),
     cpu .receive .linuxArm p 224 4 (.frame .read 48 16),
     cpu .receive .linuxArm p 228 4 (.frame .read 32 16),
     cpu .receive .linuxArm p 232 4 (.frame .read 16 16),
     cpu .receive .linuxArm p 236 4 (.frame .read 0 16),
     cpu .receive .linuxArm p 240 4 .none]
  | .linuxRV =>
    [cpu .receive .linuxRV p 178 2 .none,
     cpu .receive .linuxRV p 180 2 (.frame .read 0 8),
     cpu .receive .linuxRV p 182 2 (.frame .read 8 8),
     cpu .receive .linuxRV p 184 2 (.frame .read 16 8),
     cpu .receive .linuxRV p 186 2 (.frame .read 24 8),
     cpu .receive .linuxRV p 188 2 (.frame .read 32 8),
     cpu .receive .linuxRV p 190 2 (.frame .read 40 8),
     cpu .receive .linuxRV p 192 2 (.frame .read 48 8),
     cpu .receive .linuxRV p 194 2 (.frame .read 56 8),
     cpu .receive .linuxRV p 196 2 (.frame .read 64 8),
     cpu .receive .linuxRV p 198 2 (.frame .read 72 8),
     cpu .receive .linuxRV p 200 2 (.frame .read 80 8),
     cpu .receive .linuxRV p 202 2 (.frame .read 88 8),
     cpu .receive .linuxRV p 204 2 (.frame .read 96 8),
     cpu .receive .linuxRV p 206 2 .none,
     cpu .receive .linuxRV p 208 2 .none]
  | .linuxX86 =>
    [cpu .receive .linuxX86 p 174 5 .none,
     cpu .receive .linuxX86 p 179 4 .none,
     cpu .receive .linuxX86 p 183 2 (.frame .read 40 8),
     cpu .receive .linuxX86 p 185 2 (.frame .read 48 8),
     cpu .receive .linuxX86 p 187 2 (.frame .read 56 8),
     cpu .receive .linuxX86 p 189 2 (.frame .read 64 8),
     cpu .receive .linuxX86 p 191 1 (.frame .read 72 8),
     cpu .receive .linuxX86 p 192 1 (.frame .read 80 8),
     cpu .receive .linuxX86 p 193 1 .popReturn]
  | .macosArm =>
    [cpu .receive .macosArm p 204 4 .none,
     cpu .receive .macosArm p 208 4 (.frame .read 80 16),
     cpu .receive .macosArm p 212 4 (.frame .read 64 16),
     cpu .receive .macosArm p 216 4 (.frame .read 48 16),
     cpu .receive .macosArm p 220 4 (.frame .read 32 16),
     cpu .receive .macosArm p 224 4 (.frame .read 16 16),
     cpu .receive .macosArm p 228 4 (.frame .read 0 16),
     cpu .receive .macosArm p 232 4 .none]
  | .macosX86 =>
    [cpu .receive .macosX86 p 168 5 .none,
     cpu .receive .macosX86 p 173 4 .none,
     cpu .receive .macosX86 p 177 2 (.frame .read 40 8),
     cpu .receive .macosX86 p 179 2 (.frame .read 48 8),
     cpu .receive .macosX86 p 181 2 (.frame .read 56 8),
     cpu .receive .macosX86 p 183 2 (.frame .read 64 8),
     cpu .receive .macosX86 p 185 1 (.frame .read 72 8),
     cpu .receive .macosX86 p 186 1 (.frame .read 80 8),
     cpu .receive .macosX86 p 187 1 .popReturn]
  | .windowsArm =>
    [cpu .receive .windowsArm p 212 4 .none,
     cpu .receive .windowsArm p 216 4 (.frame .read 80 16),
     cpu .receive .windowsArm p 220 4 (.frame .read 64 16),
     cpu .receive .windowsArm p 224 4 (.frame .read 48 16),
     cpu .receive .windowsArm p 228 4 (.frame .read 32 16),
     cpu .receive .windowsArm p 232 4 (.frame .read 16 16),
     cpu .receive .windowsArm p 236 4 (.frame .read 0 16),
     cpu .receive .windowsArm p 240 4 .none]
  | .windowsX86 =>
    [cpu .receive .windowsX86 p 184 5 .none,
     cpu .receive .windowsX86 p 189 4 .none,
     cpu .receive .windowsX86 p 193 2 (.frame .read 88 8),
     cpu .receive .windowsX86 p 195 2 (.frame .read 96 8),
     cpu .receive .windowsX86 p 197 2 (.frame .read 104 8),
     cpu .receive .windowsX86 p 199 2 (.frame .read 112 8),
     cpu .receive .windowsX86 p 201 1 (.frame .read 120 8),
     cpu .receive .windowsX86 p 202 1 (.frame .read 128 8),
     cpu .receive .windowsX86 p 203 1 .popReturn]

def enter (a : Profile) (p : Key) (i n : Nat) (outer : Bool) :=
  if outer then
    testPlan p a ++ if i < n then selectPlan p i a ++ roomPlan p a else []
  else roomPlan p a

def attempt (a : Profile) (p : Key) (k : Nat) (t : Turn) :=
  preparePlan p a ++ providerPlan p (.recvfrom k t.off (ShellReceive.request (platform a) t.fd)) a ++
    resultPlan p a ++ match t.outcome with
      | none => failedPlan p a
      | some (family,_) => publishPlan p t.off a ++ decodePlan p a ++
          [.native none .adapter (.decode t.off family)] ++ backPlan p a

def loop (a : Profile) (p : Key) (n : Nat) : Nat → Nat → Bool → List Turn → List Action
  | _, i, outer, [] => enter a p i n outer ++ finishPlan p a
  | k, i, outer, t :: ts => enter a p i n outer ++ attempt a p k t ++
      loop a p n (k+1) (if t.outcome.isSome then i else i+1) t.outcome.isNone ts

def plan (a : Profile) (p : Key) (n : Nat) (ts : List Turn) :=
  beginPlan p a ++ loop a p n 0 0 true ts

end Quic.ShellUDP.Receive
