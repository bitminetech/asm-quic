import Expected.QuicShellTimeModel

namespace Quic.ShellTime
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access)
open Quic.Put24.Contract (Profile)

inductive Operand where
  | none
  | frame (rw : Access) (off width : Nat)
  | buffer (rw : Access) (off width : Nat)
  | deadline
  | pushReturn
  | popReturn

def Operand.data (r : Routine) (a : Profile) (p : Key) : Operand → List (Access × Address × Nat)
  | .none => []
  | .frame rw off w => [(rw,plus (p.frame r a) off,w)]
  | .buffer rw off w => [(rw,plus p.arg off,w)]
  | .deadline => [(.read,p.deadline,8)]
  | .pushReturn => [(.write,p.frame r a-8,8)]
  | .popReturn => [(.read,p.sp,8)]

def cpu (r : Routine) (a : Profile) (p : Key) (off width : Nat) (d : Operand) : Action :=
  .cpu ⟨plus p.entry off,width,d.data r a p⟩

def bridge (p : Key) (t : Stub) (off width : Nat) (load : Bool) : Action :=
  .cpu ⟨plus (t.thunk+p.slide) off,width,
    if load then [(.read,t.slot+p.slide,8)] else []⟩

def trap (p : Key) (off width : Nat) (q : Query) : Action :=
  .native (some ⟨plus p.entry off,width,[]⟩) .kernel q

namespace Clock

def beginPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 0 4 (.frame .write 0 16),
     cpu .clock .linuxArm p 4 4 .none,
     cpu .clock .linuxArm p 8 4 (.frame .write 16 16),
     cpu .clock .linuxArm p 12 4 (.frame .write 32 16),
     cpu .clock .linuxArm p 16 4 (.frame .write 48 16),
     cpu .clock .linuxArm p 20 4 (.frame .write 64 16),
     cpu .clock .linuxArm p 24 4 (.frame .write 80 16),
     cpu .clock .linuxArm p 28 4 .none,
     cpu .clock .linuxArm p 32 4 .none,
     cpu .clock .linuxArm p 36 4 .none,
     cpu .clock .linuxArm p 40 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 0 2 .none,
     cpu .clock .linuxRV p 2 2 (.frame .write 0 8),
     cpu .clock .linuxRV p 4 2 (.frame .write 8 8),
     cpu .clock .linuxRV p 6 2 (.frame .write 16 8),
     cpu .clock .linuxRV p 8 2 (.frame .write 24 8),
     cpu .clock .linuxRV p 10 2 (.frame .write 32 8),
     cpu .clock .linuxRV p 12 2 (.frame .write 40 8),
     cpu .clock .linuxRV p 14 2 (.frame .write 48 8),
     cpu .clock .linuxRV p 16 2 (.frame .write 56 8),
     cpu .clock .linuxRV p 18 2 (.frame .write 64 8),
     cpu .clock .linuxRV p 20 2 (.frame .write 72 8),
     cpu .clock .linuxRV p 22 2 (.frame .write 80 8),
     cpu .clock .linuxRV p 24 2 (.frame .write 88 8),
     cpu .clock .linuxRV p 26 2 (.frame .write 96 8),
     cpu .clock .linuxRV p 28 2 .none,
     cpu .clock .linuxRV p 30 2 .none,
     cpu .clock .linuxRV p 32 2 .none,
     cpu .clock .linuxRV p 34 4 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 0 1 (.frame .write 64 8),
     cpu .clock .linuxX86 p 1 1 (.frame .write 56 8),
     cpu .clock .linuxX86 p 2 2 (.frame .write 48 8),
     cpu .clock .linuxX86 p 4 2 (.frame .write 40 8),
     cpu .clock .linuxX86 p 6 2 (.frame .write 32 8),
     cpu .clock .linuxX86 p 8 2 (.frame .write 24 8),
     cpu .clock .linuxX86 p 10 4 .none,
     cpu .clock .linuxX86 p 14 3 .none,
     cpu .clock .linuxX86 p 17 5 .none,
     cpu .clock .linuxX86 p 22 4 .none,
     cpu .clock .linuxX86 p 26 5 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 0 4 (.frame .write 0 16),
     cpu .clock .macosArm p 4 4 .none,
     cpu .clock .macosArm p 8 4 (.frame .write 16 16),
     cpu .clock .macosArm p 12 4 (.frame .write 32 16),
     cpu .clock .macosArm p 16 4 (.frame .write 48 16),
     cpu .clock .macosArm p 20 4 (.frame .write 64 16),
     cpu .clock .macosArm p 24 4 (.frame .write 80 16),
     cpu .clock .macosArm p 28 4 .none,
     cpu .clock .macosArm p 32 4 .none,
     cpu .clock .macosArm p 36 4 .none,
     cpu .clock .macosArm p 40 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 0 1 (.frame .write 48 8),
     cpu .clock .macosX86 p 1 1 (.frame .write 40 8),
     cpu .clock .macosX86 p 2 2 (.frame .write 32 8),
     cpu .clock .macosX86 p 4 2 (.frame .write 24 8),
     cpu .clock .macosX86 p 6 2 (.frame .write 16 8),
     cpu .clock .macosX86 p 8 2 (.frame .write 8 8),
     cpu .clock .macosX86 p 10 4 .none,
     cpu .clock .macosX86 p 14 3 .none,
     cpu .clock .macosX86 p 17 5 .none,
     cpu .clock .macosX86 p 22 5 .pushReturn]
  | .windowsArm =>
    [cpu .clock .windowsArm p 0 4 (.frame .write 0 16),
     cpu .clock .windowsArm p 4 4 .none,
     cpu .clock .windowsArm p 8 4 (.frame .write 16 16),
     cpu .clock .windowsArm p 12 4 (.frame .write 32 16),
     cpu .clock .windowsArm p 16 4 (.frame .write 48 16),
     cpu .clock .windowsArm p 20 4 (.frame .write 64 16),
     cpu .clock .windowsArm p 24 4 (.frame .write 80 16),
     cpu .clock .windowsArm p 28 4 .none,
     cpu .clock .windowsArm p 32 4 .none,
     cpu .clock .windowsArm p 36 4 .none,
     cpu .clock .windowsArm p 40 4 .none]
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 0 1 (.frame .write 80 8),
     cpu .clock .windowsX86 p 1 1 (.frame .write 72 8),
     cpu .clock .windowsX86 p 2 2 (.frame .write 64 8),
     cpu .clock .windowsX86 p 4 2 (.frame .write 56 8),
     cpu .clock .windowsX86 p 6 2 (.frame .write 48 8),
     cpu .clock .windowsX86 p 8 2 (.frame .write 40 8),
     cpu .clock .windowsX86 p 10 4 .none,
     cpu .clock .windowsX86 p 14 3 .none,
     cpu .clock .windowsX86 p 17 3 .none,
     cpu .clock .windowsX86 p 20 5 .pushReturn]

def monoPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [trap p 44 4 .monotonic]
  | .linuxRV =>
    [trap p 38 4 .monotonic]
  | .linuxX86 =>
    [trap p 31 2 .monotonic]
  | .macosArm =>
    [bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,
     bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,
     bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false,
     .native none .first .monotonic]
  | .macosX86 =>
    [bridge p ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩ 0 6 true,
     .native none .first .monotonic]
  | .windowsArm =>
    [.native none .counter .monotonic]
  | .windowsX86 =>
    [.native none .counter .monotonic]

def monoTestPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 48 4 .none,
     cpu .clock .linuxArm p 52 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 42 2 .none,
     cpu .clock .linuxRV p 44 2 .none,
     cpu .clock .linuxRV p 46 4 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 33 6 .none,
     cpu .clock .linuxX86 p 39 2 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 44 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 27 3 .none,
     cpu .clock .macosX86 p 30 2 .none]
  | .windowsArm =>
    []
  | .windowsX86 =>
    []

def wallSetupPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 56 4 (.frame .read 96 16),
     cpu .clock .linuxArm p 60 4 .none,
     cpu .clock .linuxArm p 64 4 .none,
     cpu .clock .linuxArm p 68 4 .none,
     cpu .clock .linuxArm p 72 4 .none,
     cpu .clock .linuxArm p 76 4 .none,
     cpu .clock .linuxArm p 80 4 .none,
     cpu .clock .linuxArm p 84 4 (.buffer .write 0 8),
     cpu .clock .linuxArm p 88 4 .none,
     cpu .clock .linuxArm p 92 4 .none,
     cpu .clock .linuxArm p 96 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 50 2 (.frame .read 112 8),
     cpu .clock .linuxRV p 52 2 (.frame .read 120 8),
     cpu .clock .linuxRV p 54 4 .none,
     cpu .clock .linuxRV p 58 4 .none,
     cpu .clock .linuxRV p 62 4 .none,
     cpu .clock .linuxRV p 66 4 .none,
     cpu .clock .linuxRV p 70 4 .none,
     cpu .clock .linuxRV p 74 2 .none,
     cpu .clock .linuxRV p 76 4 (.buffer .write 0 8),
     cpu .clock .linuxRV p 80 2 .none,
     cpu .clock .linuxRV p 82 2 .none,
     cpu .clock .linuxRV p 84 4 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 41 8 (.frame .read 0 8),
     cpu .clock .linuxX86 p 49 5 (.frame .read 8 8),
     cpu .clock .linuxX86 p 54 2 .none,
     cpu .clock .linuxX86 p 56 6 .none,
     cpu .clock .linuxX86 p 62 3 .none,
     cpu .clock .linuxX86 p 65 3 .none,
     cpu .clock .linuxX86 p 68 3 (.buffer .write 0 8),
     cpu .clock .linuxX86 p 71 5 .none,
     cpu .clock .linuxX86 p 76 4 .none,
     cpu .clock .linuxX86 p 80 5 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 48 4 .none,
     cpu .clock .macosArm p 52 4 .none,
     cpu .clock .macosArm p 56 4 (.buffer .write 0 8),
     cpu .clock .macosArm p 60 4 .none,
     cpu .clock .macosArm p 64 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 32 2 .none,
     cpu .clock .macosX86 p 34 5 .none,
     cpu .clock .macosX86 p 39 3 .none,
     cpu .clock .macosX86 p 42 3 (.buffer .write 0 8),
     cpu .clock .macosX86 p 45 5 .none,
     cpu .clock .macosX86 p 50 5 .pushReturn]
  | .windowsArm =>
    [cpu .clock .windowsArm p 44 4 .none,
     cpu .clock .windowsArm p 48 4 .none]
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 25 5 .none,
     cpu .clock .windowsX86 p 30 5 .pushReturn]

def wallPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [trap p 100 4 .wall]
  | .linuxRV =>
    [trap p 88 4 .wall]
  | .linuxX86 =>
    [trap p 85 2 .wall]
  | .macosArm =>
    [bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,
     bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,
     bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false,
     .native none .first .wall]
  | .macosX86 =>
    [bridge p ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩ 0 6 true,
     .native none .first .wall]
  | .windowsArm =>
    [bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 0 4 false,
     bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 4 4 true,
     bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 8 4 false,
     .native none .first .wall]
  | .windowsX86 =>
    [bridge p ⟨0x1400206d0,[0xff,0x25,0x72,0x14,0x00,0x00],0x140021b48⟩ 0 6 true,
     .native none .first .wall]

def wallTestPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 104 4 .none,
     cpu .clock .linuxArm p 108 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 92 2 .none,
     cpu .clock .linuxRV p 94 2 .none,
     cpu .clock .linuxRV p 96 4 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 87 6 .none,
     cpu .clock .linuxX86 p 93 2 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 68 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 55 3 .none,
     cpu .clock .macosX86 p 58 2 .none]
  | .windowsArm =>
    []
  | .windowsX86 =>
    []

def randomSetupPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 112 4 (.frame .read 96 8),
     cpu .clock .linuxArm p 116 4 (.buffer .write 8 8),
     cpu .clock .linuxArm p 120 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 100 2 (.frame .read 112 8),
     cpu .clock .linuxRV p 102 4 (.buffer .write 8 8),
     cpu .clock .linuxRV p 106 2 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 95 4 (.frame .read 0 8),
     cpu .clock .linuxX86 p 99 4 (.buffer .write 8 8),
     cpu .clock .linuxX86 p 103 2 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 72 4 .none,
     cpu .clock .macosArm p 76 4 .none,
     cpu .clock .macosArm p 80 4 .none,
     cpu .clock .macosArm p 84 4 (.buffer .write 8 8)]
  | .macosX86 =>
    [cpu .clock .macosX86 p 60 2 .none,
     cpu .clock .macosX86 p 62 5 .none,
     cpu .clock .macosX86 p 67 3 .none,
     cpu .clock .macosX86 p 70 4 (.buffer .write 8 8)]
  | .windowsArm =>
    [cpu .clock .windowsArm p 52 4 (.frame .read 96 8),
     cpu .clock .windowsArm p 56 4 .none,
     cpu .clock .windowsArm p 60 4 .none,
     cpu .clock .windowsArm p 64 4 .none,
     cpu .clock .windowsArm p 68 4 .none,
     cpu .clock .windowsArm p 72 4 .none,
     cpu .clock .windowsArm p 76 4 .none,
     cpu .clock .windowsArm p 80 4 .none,
     cpu .clock .windowsArm p 84 4 .none,
     cpu .clock .windowsArm p 88 4 (.buffer .write 8 8)]
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 35 5 (.frame .read 32 8),
     cpu .clock .windowsX86 p 40 10 .none,
     cpu .clock .windowsX86 p 50 3 .none,
     cpu .clock .windowsX86 p 53 2 .none,
     cpu .clock .windowsX86 p 55 5 .none,
     cpu .clock .windowsX86 p 60 3 .none,
     cpu .clock .windowsX86 p 63 4 (.buffer .write 8 8)]

def askPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 124 4 .none,
     cpu .clock .linuxArm p 128 4 .none,
     cpu .clock .linuxArm p 132 4 .none,
     cpu .clock .linuxArm p 136 4 .none,
     cpu .clock .linuxArm p 140 4 .none,
     cpu .clock .linuxArm p 144 4 .none,
     cpu .clock .linuxArm p 148 4 .none,
     cpu .clock .linuxArm p 152 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 108 4 .none,
     cpu .clock .linuxRV p 112 4 .none,
     cpu .clock .linuxRV p 116 4 .none,
     cpu .clock .linuxRV p 120 2 .none,
     cpu .clock .linuxRV p 122 4 .none,
     cpu .clock .linuxRV p 126 4 .none,
     cpu .clock .linuxRV p 130 2 .none,
     cpu .clock .linuxRV p 132 4 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 105 4 .none,
     cpu .clock .linuxX86 p 109 2 .none,
     cpu .clock .linuxX86 p 111 5 .none,
     cpu .clock .linuxX86 p 116 5 .none,
     cpu .clock .linuxX86 p 121 3 .none,
     cpu .clock .linuxX86 p 124 2 .none,
     cpu .clock .linuxX86 p 126 5 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 88 4 .none,
     cpu .clock .macosArm p 92 4 .none,
     cpu .clock .macosArm p 96 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 74 4 .none,
     cpu .clock .macosX86 p 78 5 .none,
     cpu .clock .macosX86 p 83 5 .pushReturn]
  | .windowsArm =>
    [cpu .clock .windowsArm p 92 4 .none,
     cpu .clock .windowsArm p 96 4 .none,
     cpu .clock .windowsArm p 100 4 .none,
     cpu .clock .windowsArm p 104 4 .none,
     cpu .clock .windowsArm p 108 4 .none]
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 67 2 .none,
     cpu .clock .windowsX86 p 69 4 .none,
     cpu .clock .windowsX86 p 73 6 .none,
     cpu .clock .windowsX86 p 79 6 .none,
     cpu .clock .windowsX86 p 85 5 .pushReturn]

def givePlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [trap p 156 4 q]
  | .linuxRV =>
    [trap p 136 4 q]
  | .linuxX86 =>
    [trap p 131 2 q]
  | .macosArm =>
    [bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 0 4 false,
     bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 4 4 true,
     bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 8 4 false,
     .native none .second q]
  | .macosX86 =>
    [bridge p ⟨0x10001ea90,[0xff,0x25,0xca,0x75,0x00,0x00],0x100026060⟩ 0 6 true,
     .native none .second q]
  | .windowsArm =>
    [bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 0 4 false,
     bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 4 4 true,
     bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 8 4 false,
     .native none .second q]
  | .windowsX86 =>
    [bridge p ⟨0x1400206e0,[0xff,0x25,0x0a,0x15,0x00,0x00],0x140021bf0⟩ 0 6 true,
     .native none .second q]

def checkPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 160 4 .none,
     cpu .clock .linuxArm p 164 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 140 4 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 133 3 .none,
     cpu .clock .linuxX86 p 136 2 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 100 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 88 2 .none,
     cpu .clock .macosX86 p 90 2 .none]
  | .windowsArm =>
    [cpu .clock .windowsArm p 112 4 .none]
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 90 2 .none,
     cpu .clock .windowsX86 p 92 2 .none]

def nextReadPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 168 4 .none,
     cpu .clock .linuxArm p 172 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 144 2 .none,
     cpu .clock .linuxRV p 146 2 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 138 3 .none,
     cpu .clock .linuxX86 p 141 2 .none]
  | .macosArm =>
    []
  | .macosX86 =>
    []
  | .windowsArm =>
    []
  | .windowsX86 =>
    []

def successPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 124 4 .none,
     cpu .clock .linuxArm p 128 4 .none,
     cpu .clock .linuxArm p 176 4 .none,
     cpu .clock .linuxArm p 180 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 108 4 .none,
     cpu .clock .linuxRV p 112 4 .none,
     cpu .clock .linuxRV p 148 2 .none,
     cpu .clock .linuxRV p 150 2 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 105 4 .none,
     cpu .clock .linuxX86 p 109 2 .none,
     cpu .clock .linuxX86 p 143 5 .none,
     cpu .clock .linuxX86 p 148 2 .none]
  | .macosArm =>
    [cpu .clock .macosArm p 104 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 92 5 .none,
     cpu .clock .macosX86 p 97 2 .none]
  | .windowsArm =>
    [cpu .clock .windowsArm p 116 4 .none]
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 94 5 .none,
     cpu .clock .windowsX86 p 99 2 .none]

def failurePlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 184 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 152 2 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 150 5 .none]
  | .macosArm =>
    []
  | .macosX86 =>
    [cpu .clock .macosX86 p 99 5 .none]
  | .windowsArm =>
    []
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 101 5 .none]

def restorePlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .clock .linuxArm p 188 4 (.frame .read 80 16),
     cpu .clock .linuxArm p 192 4 (.frame .read 64 16),
     cpu .clock .linuxArm p 196 4 (.frame .read 48 16),
     cpu .clock .linuxArm p 200 4 (.frame .read 32 16),
     cpu .clock .linuxArm p 204 4 (.frame .read 16 16),
     cpu .clock .linuxArm p 208 4 (.frame .read 0 16),
     cpu .clock .linuxArm p 212 4 .none]
  | .linuxRV =>
    [cpu .clock .linuxRV p 154 2 (.frame .read 0 8),
     cpu .clock .linuxRV p 156 2 (.frame .read 8 8),
     cpu .clock .linuxRV p 158 2 (.frame .read 16 8),
     cpu .clock .linuxRV p 160 2 (.frame .read 24 8),
     cpu .clock .linuxRV p 162 2 (.frame .read 32 8),
     cpu .clock .linuxRV p 164 2 (.frame .read 40 8),
     cpu .clock .linuxRV p 166 2 (.frame .read 48 8),
     cpu .clock .linuxRV p 168 2 (.frame .read 56 8),
     cpu .clock .linuxRV p 170 2 (.frame .read 64 8),
     cpu .clock .linuxRV p 172 2 (.frame .read 72 8),
     cpu .clock .linuxRV p 174 2 (.frame .read 80 8),
     cpu .clock .linuxRV p 176 2 (.frame .read 88 8),
     cpu .clock .linuxRV p 178 2 (.frame .read 96 8),
     cpu .clock .linuxRV p 180 2 .none,
     cpu .clock .linuxRV p 182 2 .none]
  | .linuxX86 =>
    [cpu .clock .linuxX86 p 155 4 .none,
     cpu .clock .linuxX86 p 159 2 (.frame .read 24 8),
     cpu .clock .linuxX86 p 161 2 (.frame .read 32 8),
     cpu .clock .linuxX86 p 163 2 (.frame .read 40 8),
     cpu .clock .linuxX86 p 165 2 (.frame .read 48 8),
     cpu .clock .linuxX86 p 167 1 (.frame .read 56 8),
     cpu .clock .linuxX86 p 168 1 (.frame .read 64 8),
     cpu .clock .linuxX86 p 169 1 .popReturn]
  | .macosArm =>
    [cpu .clock .macosArm p 108 4 .none,
     cpu .clock .macosArm p 112 4 (.frame .read 80 16),
     cpu .clock .macosArm p 116 4 (.frame .read 64 16),
     cpu .clock .macosArm p 120 4 (.frame .read 48 16),
     cpu .clock .macosArm p 124 4 (.frame .read 32 16),
     cpu .clock .macosArm p 128 4 (.frame .read 16 16),
     cpu .clock .macosArm p 132 4 (.frame .read 0 16),
     cpu .clock .macosArm p 136 4 .none]
  | .macosX86 =>
    [cpu .clock .macosX86 p 104 4 .none,
     cpu .clock .macosX86 p 108 2 (.frame .read 8 8),
     cpu .clock .macosX86 p 110 2 (.frame .read 16 8),
     cpu .clock .macosX86 p 112 2 (.frame .read 24 8),
     cpu .clock .macosX86 p 114 2 (.frame .read 32 8),
     cpu .clock .macosX86 p 116 1 (.frame .read 40 8),
     cpu .clock .macosX86 p 117 1 (.frame .read 48 8),
     cpu .clock .macosX86 p 118 1 .popReturn]
  | .windowsArm =>
    [cpu .clock .windowsArm p 120 4 .none,
     cpu .clock .windowsArm p 124 4 (.frame .read 80 16),
     cpu .clock .windowsArm p 128 4 (.frame .read 64 16),
     cpu .clock .windowsArm p 132 4 (.frame .read 48 16),
     cpu .clock .windowsArm p 136 4 (.frame .read 32 16),
     cpu .clock .windowsArm p 140 4 (.frame .read 16 16),
     cpu .clock .windowsArm p 144 4 (.frame .read 0 16),
     cpu .clock .windowsArm p 148 4 .none]
  | .windowsX86 =>
    [cpu .clock .windowsX86 p 106 4 .none,
     cpu .clock .windowsX86 p 110 2 (.frame .read 40 8),
     cpu .clock .windowsX86 p 112 2 (.frame .read 48 8),
     cpu .clock .windowsX86 p 114 2 (.frame .read 56 8),
     cpu .clock .windowsX86 p 116 2 (.frame .read 64 8),
     cpu .clock .windowsX86 p 118 1 (.frame .read 72 8),
     cpu .clock .windowsX86 p 119 1 (.frame .read 80 8),
     cpu .clock .windowsX86 p 120 1 .popReturn]

def failPath (a : Profile) (p : Key) := failurePlan p a ++ restorePlan p a
def okPath (a : Profile) (p : Key) := successPlan p a ++ restorePlan p a

def randomPath (a : Profile) (p : Key) : List (Query × Public) → List Action
  | [] => okPath a p
  | (q,v) :: rest =>
    askPlan p a ++ givePlan p q a ++ checkPlan p a ++
      match v with
      | .delivered _ => nextReadPlan p a ++ randomPath a p rest
      | _ => failPath a p

def afterWall (a : Profile) (p : Key) : List (Query × Public) → List Action
  | [] => failPath a p
  | x :: xs => randomSetupPlan p a ++ randomPath a p (x :: xs)

def afterMono (a : Profile) (p : Key) : List (Query × Public) → List Action
  | [] => failPath a p
  | _ :: xs => wallSetupPlan p a ++ wallPlan p a ++ wallTestPlan p a ++ afterWall a p xs

def plan (a : Profile) (p : Key) (_deadline : Word) : List (Query × Public) → List Action
  | [] => []
  | _ :: xs => beginPlan p a ++ monoPlan p a ++ monoTestPlan p a ++ afterMono a p xs

end Clock
end Quic.ShellTime
