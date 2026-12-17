import Expected.QuicShellBindModel

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access)
open Quic.Put24.Contract (Profile)

inductive Operand where
  | none
  | frame (rw : Access) (off width : Nat)
  | buffer (rw : Access) (off width : Nat)
  | request (off width : Nat)
  | store (off width : Nat)
  | pushReturn
  | popReturn

def Operand.data (r : Routine) (a : Profile) (p : Key) : Operand → List (Access × Address × Nat)
  | .none => []
  | .frame rw off w => [(rw,plus (p.frame r a) off,w)]
  | .buffer rw off w => [(rw,plus p.arg off,w)]
  | .request off w => [(.read,plus p.input off,w)]
  | .store off w => [(.write,plus p.list off,w)]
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
    [cpu .bind .linuxArm p 0 4 (.frame .write 0 16),
     cpu .bind .linuxArm p 4 4 .none,
     cpu .bind .linuxArm p 8 4 (.frame .write 16 16),
     cpu .bind .linuxArm p 12 4 (.frame .write 32 16),
     cpu .bind .linuxArm p 16 4 (.frame .write 48 16),
     cpu .bind .linuxArm p 20 4 (.frame .write 64 16),
     cpu .bind .linuxArm p 24 4 (.frame .write 80 16),
     cpu .bind .linuxArm p 28 4 .none,
     cpu .bind .linuxArm p 32 4 .none,
     cpu .bind .linuxArm p 36 4 .none,
     cpu .bind .linuxArm p 40 4 (.buffer .read 8 8),
     cpu .bind .linuxArm p 44 4 .none,
     cpu .bind .linuxArm p 48 4 .none,
     cpu .bind .linuxArm p 52 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 0 2 .none,
     cpu .bind .linuxRV p 2 2 (.frame .write 0 8),
     cpu .bind .linuxRV p 4 2 (.frame .write 8 8),
     cpu .bind .linuxRV p 6 2 (.frame .write 16 8),
     cpu .bind .linuxRV p 8 2 (.frame .write 24 8),
     cpu .bind .linuxRV p 10 2 (.frame .write 32 8),
     cpu .bind .linuxRV p 12 2 (.frame .write 40 8),
     cpu .bind .linuxRV p 14 2 (.frame .write 48 8),
     cpu .bind .linuxRV p 16 2 (.frame .write 56 8),
     cpu .bind .linuxRV p 18 2 (.frame .write 64 8),
     cpu .bind .linuxRV p 20 2 (.frame .write 72 8),
     cpu .bind .linuxRV p 22 2 (.frame .write 80 8),
     cpu .bind .linuxRV p 24 2 (.frame .write 88 8),
     cpu .bind .linuxRV p 26 2 (.frame .write 96 8),
     cpu .bind .linuxRV p 28 2 .none,
     cpu .bind .linuxRV p 30 2 .none,
     cpu .bind .linuxRV p 32 2 .none,
     cpu .bind .linuxRV p 34 4 (.buffer .read 8 8),
     cpu .bind .linuxRV p 38 2 .none,
     cpu .bind .linuxRV p 40 2 .none,
     cpu .bind .linuxRV p 42 4 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 0 1 (.frame .write 96 8),
     cpu .bind .linuxX86 p 1 1 (.frame .write 88 8),
     cpu .bind .linuxX86 p 2 2 (.frame .write 80 8),
     cpu .bind .linuxX86 p 4 2 (.frame .write 72 8),
     cpu .bind .linuxX86 p 6 2 (.frame .write 64 8),
     cpu .bind .linuxX86 p 8 2 (.frame .write 56 8),
     cpu .bind .linuxX86 p 10 4 .none,
     cpu .bind .linuxX86 p 14 3 .none,
     cpu .bind .linuxX86 p 17 3 .none,
     cpu .bind .linuxX86 p 20 3 .none,
     cpu .bind .linuxX86 p 23 5 .none,
     cpu .bind .linuxX86 p 28 5 (.buffer .read 8 8),
     cpu .bind .linuxX86 p 33 6 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 0 4 (.frame .write 0 16),
     cpu .bind .macosArm p 4 4 .none,
     cpu .bind .macosArm p 8 4 (.frame .write 16 16),
     cpu .bind .macosArm p 12 4 (.frame .write 32 16),
     cpu .bind .macosArm p 16 4 (.frame .write 48 16),
     cpu .bind .macosArm p 20 4 (.frame .write 64 16),
     cpu .bind .macosArm p 24 4 (.frame .write 80 16),
     cpu .bind .macosArm p 28 4 .none,
     cpu .bind .macosArm p 32 4 .none,
     cpu .bind .macosArm p 36 4 .none,
     cpu .bind .macosArm p 40 4 (.buffer .read 8 8),
     cpu .bind .macosArm p 44 4 .none,
     cpu .bind .macosArm p 48 4 .none,
     cpu .bind .macosArm p 52 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 0 1 (.frame .write 96 8),
     cpu .bind .macosX86 p 1 1 (.frame .write 88 8),
     cpu .bind .macosX86 p 2 2 (.frame .write 80 8),
     cpu .bind .macosX86 p 4 2 (.frame .write 72 8),
     cpu .bind .macosX86 p 6 2 (.frame .write 64 8),
     cpu .bind .macosX86 p 8 2 (.frame .write 56 8),
     cpu .bind .macosX86 p 10 4 .none,
     cpu .bind .macosX86 p 14 3 .none,
     cpu .bind .macosX86 p 17 3 .none,
     cpu .bind .macosX86 p 20 3 .none,
     cpu .bind .macosX86 p 23 5 .none,
     cpu .bind .macosX86 p 28 5 (.buffer .read 8 8),
     cpu .bind .macosX86 p 33 6 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 0 4 (.frame .write 0 16),
     cpu .bind .windowsArm p 4 4 .none,
     cpu .bind .windowsArm p 8 4 (.frame .write 16 16),
     cpu .bind .windowsArm p 12 4 (.frame .write 32 16),
     cpu .bind .windowsArm p 16 4 (.frame .write 48 16),
     cpu .bind .windowsArm p 20 4 (.frame .write 64 16),
     cpu .bind .windowsArm p 24 4 (.frame .write 80 16),
     cpu .bind .windowsArm p 28 4 .none,
     cpu .bind .windowsArm p 32 4 .none,
     cpu .bind .windowsArm p 36 4 .none,
     cpu .bind .windowsArm p 40 4 (.buffer .read 8 8),
     cpu .bind .windowsArm p 44 4 .none,
     cpu .bind .windowsArm p 48 4 .none,
     cpu .bind .windowsArm p 52 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 0 1 (.frame .write 128 8),
     cpu .bind .windowsX86 p 1 1 (.frame .write 120 8),
     cpu .bind .windowsX86 p 2 2 (.frame .write 112 8),
     cpu .bind .windowsX86 p 4 2 (.frame .write 104 8),
     cpu .bind .windowsX86 p 6 2 (.frame .write 96 8),
     cpu .bind .windowsX86 p 8 2 (.frame .write 88 8),
     cpu .bind .windowsX86 p 10 4 .none,
     cpu .bind .windowsX86 p 14 3 .none,
     cpu .bind .windowsX86 p 17 3 .none,
     cpu .bind .windowsX86 p 20 3 .none,
     cpu .bind .windowsX86 p 23 5 .none,
     cpu .bind .windowsX86 p 28 5 (.buffer .read 8 8),
     cpu .bind .windowsX86 p 33 6 .none]

def initializePlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 56 4 .none,
     cpu .bind .linuxArm p 60 4 (.store 0 8),
     cpu .bind .linuxArm p 64 4 (.store 8 8),
     cpu .bind .linuxArm p 68 4 (.store 16 8),
     cpu .bind .linuxArm p 72 4 (.store 24 8),
     cpu .bind .linuxArm p 76 4 (.store 32 8)]
  | .linuxRV =>
    [cpu .bind .linuxRV p 46 2 .none,
     cpu .bind .linuxRV p 48 4 (.store 0 8),
     cpu .bind .linuxRV p 52 4 (.store 8 8),
     cpu .bind .linuxRV p 56 4 (.store 16 8),
     cpu .bind .linuxRV p 60 4 (.store 24 8),
     cpu .bind .linuxRV p 64 4 (.store 32 8)]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 39 8 (.store 0 8),
     cpu .bind .linuxX86 p 47 9 (.store 8 8),
     cpu .bind .linuxX86 p 56 2 .none,
     cpu .bind .linuxX86 p 58 5 (.store 16 8),
     cpu .bind .linuxX86 p 63 5 (.store 24 8),
     cpu .bind .linuxX86 p 68 5 (.store 32 8)]
  | .macosArm =>
    [cpu .bind .macosArm p 56 4 .none,
     cpu .bind .macosArm p 60 4 (.store 0 8),
     cpu .bind .macosArm p 64 4 (.store 8 8),
     cpu .bind .macosArm p 68 4 (.store 16 8),
     cpu .bind .macosArm p 72 4 (.store 24 8),
     cpu .bind .macosArm p 76 4 (.store 32 8)]
  | .macosX86 =>
    [cpu .bind .macosX86 p 39 8 (.store 0 8),
     cpu .bind .macosX86 p 47 9 (.store 8 8),
     cpu .bind .macosX86 p 56 2 .none,
     cpu .bind .macosX86 p 58 5 (.store 16 8),
     cpu .bind .macosX86 p 63 5 (.store 24 8),
     cpu .bind .macosX86 p 68 5 (.store 32 8)]
  | .windowsArm =>
    [cpu .bind .windowsArm p 56 4 .none,
     cpu .bind .windowsArm p 60 4 (.store 0 8),
     cpu .bind .windowsArm p 64 4 (.store 8 8),
     cpu .bind .windowsArm p 68 4 (.store 16 8),
     cpu .bind .windowsArm p 72 4 (.store 24 8),
     cpu .bind .windowsArm p 76 4 (.store 32 8)]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 39 8 (.store 0 8),
     cpu .bind .windowsX86 p 47 9 (.store 8 8),
     cpu .bind .windowsX86 p 56 2 .none,
     cpu .bind .windowsX86 p 58 5 (.store 16 8),
     cpu .bind .windowsX86 p 63 5 (.store 24 8),
     cpu .bind .windowsX86 p 68 5 (.store 32 8)]

def socketPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 80 4 (.request 0 8),
     cpu .bind .linuxArm p 84 4 .none,
     cpu .bind .linuxArm p 88 4 .none,
     cpu .bind .linuxArm p 92 4 .none,
     cpu .bind .linuxArm p 96 4 .none,
     cpu .bind .linuxArm p 100 4 .none,
     cpu .bind .linuxArm p 104 4 .none,
     cpu .bind .linuxArm p 108 4 .none,
     cpu .bind .linuxArm p 112 4 .none,
     trap p 116 4 q,
     cpu .bind .linuxArm p 120 4 .none,
     cpu .bind .linuxArm p 124 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 68 4 (.request 0 8),
     cpu .bind .linuxRV p 72 2 .none,
     cpu .bind .linuxRV p 74 2 .none,
     cpu .bind .linuxRV p 76 4 .none,
     cpu .bind .linuxRV p 80 2 .none,
     cpu .bind .linuxRV p 82 4 .none,
     cpu .bind .linuxRV p 86 4 .none,
     cpu .bind .linuxRV p 90 2 .none,
     cpu .bind .linuxRV p 92 4 .none,
     trap p 96 4 q,
     cpu .bind .linuxRV p 100 2 .none,
     cpu .bind .linuxRV p 102 2 .none,
     cpu .bind .linuxRV p 104 4 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 73 5 .none,
     cpu .bind .linuxX86 p 78 5 .none,
     cpu .bind .linuxX86 p 83 5 (.request 0 8),
     cpu .bind .linuxX86 p 88 3 .none,
     cpu .bind .linuxX86 p 91 5 .none,
     cpu .bind .linuxX86 p 96 2 .none,
     cpu .bind .linuxX86 p 98 5 .none,
     trap p 103 2 q,
     cpu .bind .linuxX86 p 105 6 .none,
     cpu .bind .linuxX86 p 111 6 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 80 4 (.request 0 8),
     cpu .bind .macosArm p 84 4 .none,
     cpu .bind .macosArm p 88 4 .none,
     cpu .bind .macosArm p 92 4 .none,
     cpu .bind .macosArm p 96 4 .none,
     cpu .bind .macosArm p 100 4 .none,
     cpu .bind .macosArm p 104 4 .none,
     cpu .bind .macosArm p 108 4 .none,
     bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 0 4 false,
     bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 4 4 true,
     bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 8 4 false,
     .native none (.api 0) q,
     cpu .bind .macosArm p 112 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 73 5 .none,
     cpu .bind .macosX86 p 78 5 .none,
     cpu .bind .macosX86 p 83 5 (.request 0 8),
     cpu .bind .macosX86 p 88 3 .none,
     cpu .bind .macosX86 p 91 5 .none,
     cpu .bind .macosX86 p 96 2 .none,
     cpu .bind .macosX86 p 98 5 .pushReturn,
     bridge p ⟨0x10001eac0,[0xff,0x25,0xda,0x75,0x00,0x00],0x1000260a0⟩ 0 6 true,
     .native none (.api 0) q,
     cpu .bind .macosX86 p 103 2 .none,
     cpu .bind .macosX86 p 105 6 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 88 4 .none,
     cpu .bind .windowsArm p 92 4 (.store 32 8),
     cpu .bind .windowsArm p 96 4 (.request 0 8),
     cpu .bind .windowsArm p 100 4 .none,
     cpu .bind .windowsArm p 104 4 .none,
     cpu .bind .windowsArm p 108 4 .none,
     cpu .bind .windowsArm p 112 4 .none,
     cpu .bind .windowsArm p 116 4 .none,
     cpu .bind .windowsArm p 120 4 .none,
     cpu .bind .windowsArm p 124 4 .none,
     bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 0 4 false,
     bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 4 4 true,
     bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 8 4 false,
     .native none (.api 0) q,
     cpu .bind .windowsArm p 128 4 .none,
     cpu .bind .windowsArm p 132 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 86 9 (.store 32 8),
     cpu .bind .windowsX86 p 95 5 .none,
     cpu .bind .windowsX86 p 100 5 .none,
     cpu .bind .windowsX86 p 105 5 (.request 0 8),
     cpu .bind .windowsX86 p 110 3 .none,
     cpu .bind .windowsX86 p 113 5 .none,
     cpu .bind .windowsX86 p 118 6 .none,
     cpu .bind .windowsX86 p 124 5 .pushReturn,
     bridge p ⟨0x140020630,[0xff,0x25,0xaa,0x15,0x00,0x00],0x140021be0⟩ 0 6 true,
     .native none (.api 0) q,
     cpu .bind .windowsX86 p 129 4 .none,
     cpu .bind .windowsX86 p 133 6 .none]

def savedPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 128 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 108 2 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 117 3 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 116 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 111 3 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 136 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 139 3 .none]

def familyPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 132 4 (.request 0 8),
     cpu .bind .linuxArm p 136 4 .none,
     cpu .bind .linuxArm p 140 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 110 4 (.request 0 8),
     cpu .bind .linuxRV p 114 2 .none,
     cpu .bind .linuxRV p 116 4 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 120 5 (.request 0 8),
     cpu .bind .linuxX86 p 125 2 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 204 4 (.request 0 8),
     cpu .bind .macosArm p 208 4 .none,
     cpu .bind .macosArm p 212 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 224 5 (.request 0 8),
     cpu .bind .macosX86 p 229 2 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 184 4 (.request 0 8),
     cpu .bind .windowsArm p 188 4 .none,
     cpu .bind .windowsArm p 192 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 196 5 (.request 0 8),
     cpu .bind .windowsX86 p 201 2 .none]

def onlyPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 144 4 .none,
     cpu .bind .linuxArm p 148 4 (.frame .write 136 4),
     cpu .bind .linuxArm p 152 4 .none,
     cpu .bind .linuxArm p 156 4 .none,
     cpu .bind .linuxArm p 160 4 .none,
     cpu .bind .linuxArm p 164 4 .none,
     cpu .bind .linuxArm p 168 4 .none,
     cpu .bind .linuxArm p 172 4 .none,
     trap p 176 4 q,
     cpu .bind .linuxArm p 180 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 120 2 .none,
     cpu .bind .linuxRV p 122 2 (.frame .write 152 4),
     cpu .bind .linuxRV p 124 2 .none,
     cpu .bind .linuxRV p 126 4 .none,
     cpu .bind .linuxRV p 130 2 .none,
     cpu .bind .linuxRV p 132 2 .none,
     cpu .bind .linuxRV p 134 2 .none,
     cpu .bind .linuxRV p 136 4 .none,
     trap p 140 4 q,
     cpu .bind .linuxRV p 144 2 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 127 8 (.frame .write 40 4),
     cpu .bind .linuxX86 p 135 3 .none,
     cpu .bind .linuxX86 p 138 5 .none,
     cpu .bind .linuxX86 p 143 5 .none,
     cpu .bind .linuxX86 p 148 5 .none,
     cpu .bind .linuxX86 p 153 6 .none,
     cpu .bind .linuxX86 p 159 5 .none,
     trap p 164 2 q,
     cpu .bind .linuxX86 p 166 2 .none,
     cpu .bind .linuxX86 p 168 6 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 216 4 .none,
     cpu .bind .macosArm p 220 4 (.frame .write 136 4),
     cpu .bind .macosArm p 224 4 .none,
     cpu .bind .macosArm p 228 4 .none,
     cpu .bind .macosArm p 232 4 .none,
     cpu .bind .macosArm p 236 4 .none,
     cpu .bind .macosArm p 240 4 .none,
     cpu .bind .macosArm p 244 4 .none,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 0 4 false,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 4 4 true,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 8 4 false,
     .native none (.api 1) q,
     cpu .bind .macosArm p 248 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 231 8 (.frame .write 40 4),
     cpu .bind .macosX86 p 239 3 .none,
     cpu .bind .macosX86 p 242 5 .none,
     cpu .bind .macosX86 p 247 5 .none,
     cpu .bind .macosX86 p 252 5 .none,
     cpu .bind .macosX86 p 257 6 .none,
     cpu .bind .macosX86 p 263 5 .pushReturn,
     bridge p ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩ 0 6 true,
     .native none (.api 1) q,
     cpu .bind .macosX86 p 268 2 .none,
     cpu .bind .macosX86 p 270 6 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 196 4 .none,
     cpu .bind .windowsArm p 200 4 (.frame .write 136 4),
     cpu .bind .windowsArm p 204 4 .none,
     cpu .bind .windowsArm p 208 4 .none,
     cpu .bind .windowsArm p 212 4 .none,
     cpu .bind .windowsArm p 216 4 .none,
     cpu .bind .windowsArm p 220 4 .none,
     cpu .bind .windowsArm p 224 4 .none,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 0 4 false,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 4 4 true,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 8 4 false,
     .native none (.api 1) q,
     cpu .bind .windowsArm p 228 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 203 8 (.frame .write 84 4),
     cpu .bind .windowsX86 p 211 3 .none,
     cpu .bind .windowsX86 p 214 5 .none,
     cpu .bind .windowsX86 p 219 6 .none,
     cpu .bind .windowsX86 p 225 5 .none,
     cpu .bind .windowsX86 p 230 9 (.frame .write 32 8),
     cpu .bind .windowsX86 p 239 5 .pushReturn,
     bridge p ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩ 0 6 true,
     .native none (.api 1) q,
     cpu .bind .windowsX86 p 244 2 .none,
     cpu .bind .windowsX86 p 246 6 .none]

def recvPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 184 4 .none,
     cpu .bind .linuxArm p 188 4 (.frame .write 136 4),
     cpu .bind .linuxArm p 192 4 .none,
     cpu .bind .linuxArm p 196 4 .none,
     cpu .bind .linuxArm p 200 4 .none,
     cpu .bind .linuxArm p 204 4 .none,
     cpu .bind .linuxArm p 208 4 .none,
     cpu .bind .linuxArm p 212 4 .none,
     trap p 216 4 q]
  | .linuxRV =>
    [cpu .bind .linuxRV p 146 4 .none,
     cpu .bind .linuxRV p 150 2 (.frame .write 152 4),
     cpu .bind .linuxRV p 152 2 .none,
     cpu .bind .linuxRV p 154 2 .none,
     cpu .bind .linuxRV p 156 2 .none,
     cpu .bind .linuxRV p 158 2 .none,
     cpu .bind .linuxRV p 160 2 .none,
     cpu .bind .linuxRV p 162 4 .none,
     trap p 166 4 q]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 174 8 (.frame .write 40 4),
     cpu .bind .linuxX86 p 182 3 .none,
     cpu .bind .linuxX86 p 185 5 .none,
     cpu .bind .linuxX86 p 190 5 .none,
     cpu .bind .linuxX86 p 195 5 .none,
     cpu .bind .linuxX86 p 200 6 .none,
     cpu .bind .linuxX86 p 206 5 .none,
     trap p 211 2 q]
  | .macosArm =>
    [cpu .bind .macosArm p 252 4 .none,
     cpu .bind .macosArm p 256 4 .none,
     cpu .bind .macosArm p 260 4 (.frame .write 136 4),
     cpu .bind .macosArm p 264 4 .none,
     cpu .bind .macosArm p 268 4 .none,
     cpu .bind .macosArm p 272 4 .none,
     cpu .bind .macosArm p 276 4 .none,
     cpu .bind .macosArm p 280 4 .none,
     cpu .bind .macosArm p 284 4 .none,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 0 4 false,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 4 4 true,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 8 4 false,
     .native none (.api 1) q]
  | .macosX86 =>
    [cpu .bind .macosX86 p 276 8 (.frame .write 40 4),
     cpu .bind .macosX86 p 284 3 .none,
     cpu .bind .macosX86 p 287 5 .none,
     cpu .bind .macosX86 p 292 5 .none,
     cpu .bind .macosX86 p 297 5 .none,
     cpu .bind .macosX86 p 302 6 .none,
     cpu .bind .macosX86 p 308 5 .pushReturn,
     bridge p ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩ 0 6 true,
     .native none (.api 1) q]
  | .windowsArm =>
    [cpu .bind .windowsArm p 232 4 .none,
     cpu .bind .windowsArm p 236 4 .none,
     cpu .bind .windowsArm p 240 4 (.frame .write 136 4),
     cpu .bind .windowsArm p 244 4 .none,
     cpu .bind .windowsArm p 248 4 .none,
     cpu .bind .windowsArm p 252 4 .none,
     cpu .bind .windowsArm p 256 4 .none,
     cpu .bind .windowsArm p 260 4 .none,
     cpu .bind .windowsArm p 264 4 .none,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 0 4 false,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 4 4 true,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 8 4 false,
     .native none (.api 1) q]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 252 8 (.frame .write 84 4),
     cpu .bind .windowsX86 p 260 3 .none,
     cpu .bind .windowsX86 p 263 5 .none,
     cpu .bind .windowsX86 p 268 6 .none,
     cpu .bind .windowsX86 p 274 5 .none,
     cpu .bind .windowsX86 p 279 9 (.frame .write 32 8),
     cpu .bind .windowsX86 p 288 5 .pushReturn,
     bridge p ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩ 0 6 true,
     .native none (.api 1) q]

def sendPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 220 4 .none,
     cpu .bind .linuxArm p 224 4 .none,
     cpu .bind .linuxArm p 228 4 .none,
     cpu .bind .linuxArm p 232 4 .none,
     cpu .bind .linuxArm p 236 4 .none,
     cpu .bind .linuxArm p 240 4 .none,
     trap p 244 4 q]
  | .linuxRV =>
    [cpu .bind .linuxRV p 170 2 .none,
     cpu .bind .linuxRV p 172 2 .none,
     cpu .bind .linuxRV p 174 2 .none,
     cpu .bind .linuxRV p 176 2 .none,
     cpu .bind .linuxRV p 178 2 .none,
     cpu .bind .linuxRV p 180 4 .none,
     trap p 184 4 q]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 213 3 .none,
     cpu .bind .linuxX86 p 216 5 .none,
     cpu .bind .linuxX86 p 221 5 .none,
     cpu .bind .linuxX86 p 226 5 .none,
     cpu .bind .linuxX86 p 231 6 .none,
     cpu .bind .linuxX86 p 237 5 .none,
     trap p 242 2 q]
  | .macosArm =>
    [cpu .bind .macosArm p 288 4 .none,
     cpu .bind .macosArm p 292 4 .none,
     cpu .bind .macosArm p 296 4 .none,
     cpu .bind .macosArm p 300 4 .none,
     cpu .bind .macosArm p 304 4 .none,
     cpu .bind .macosArm p 308 4 .none,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 0 4 false,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 4 4 true,
     bridge p ⟨0x10001c5d4,[0x70,0x00,0x00,0x90,0x10,0x4e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028098⟩ 8 4 false,
     .native none (.api 1) q]
  | .macosX86 =>
    [cpu .bind .macosX86 p 313 3 .none,
     cpu .bind .macosX86 p 316 5 .none,
     cpu .bind .macosX86 p 321 5 .none,
     cpu .bind .macosX86 p 326 5 .none,
     cpu .bind .macosX86 p 331 6 .none,
     cpu .bind .macosX86 p 337 5 .pushReturn,
     bridge p ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩ 0 6 true,
     .native none (.api 1) q]
  | .windowsArm =>
    [cpu .bind .windowsArm p 268 4 .none,
     cpu .bind .windowsArm p 272 4 .none,
     cpu .bind .windowsArm p 276 4 .none,
     cpu .bind .windowsArm p 280 4 .none,
     cpu .bind .windowsArm p 284 4 .none,
     cpu .bind .windowsArm p 288 4 .none,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 0 4 false,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 4 4 true,
     bridge p ⟨0x14001dcf8,[0x10,0x00,0x00,0xb0,0x10,0x22,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec40⟩ 8 4 false,
     .native none (.api 1) q]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 293 3 .none,
     cpu .bind .windowsX86 p 296 5 .none,
     cpu .bind .windowsX86 p 301 6 .none,
     cpu .bind .windowsX86 p 307 5 .none,
     cpu .bind .windowsX86 p 312 9 (.frame .write 32 8),
     cpu .bind .windowsX86 p 321 5 .pushReturn,
     bridge p ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩ 0 6 true,
     .native none (.api 1) q]

def encodePlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 248 4 .none,
     cpu .bind .linuxArm p 252 4 .none,
     cpu .bind .linuxArm p 256 4 .none,
     cpu .bind .linuxArm p 260 4 .none,
     .native none (.child .encode) q]
  | .linuxRV =>
    [cpu .bind .linuxRV p 188 2 .none,
     cpu .bind .linuxRV p 190 2 .none,
     cpu .bind .linuxRV p 192 2 .none,
     cpu .bind .linuxRV p 194 4 .none,
     .native none (.child .encode) q]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 244 3 .none,
     cpu .bind .linuxX86 p 247 4 .none,
     cpu .bind .linuxX86 p 251 5 .none,
     cpu .bind .linuxX86 p 256 5 .pushReturn,
     .native none (.child .encode) q]
  | .macosArm =>
    [cpu .bind .macosArm p 312 4 .none,
     cpu .bind .macosArm p 316 4 .none,
     cpu .bind .macosArm p 320 4 .none,
     cpu .bind .macosArm p 324 4 .none,
     .native none (.child .encode) q]
  | .macosX86 =>
    [cpu .bind .macosX86 p 342 3 .none,
     cpu .bind .macosX86 p 345 4 .none,
     cpu .bind .macosX86 p 349 5 .none,
     cpu .bind .macosX86 p 354 5 .pushReturn,
     .native none (.child .encode) q]
  | .windowsArm =>
    [cpu .bind .windowsArm p 292 4 .none,
     cpu .bind .windowsArm p 296 4 .none,
     cpu .bind .windowsArm p 300 4 .none,
     cpu .bind .windowsArm p 304 4 .none,
     .native none (.child .encode) q]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 326 3 .none,
     cpu .bind .windowsX86 p 329 5 .none,
     cpu .bind .windowsX86 p 334 5 .none,
     cpu .bind .windowsX86 p 339 5 .pushReturn,
     .native none (.child .encode) q]

def attachPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 264 4 (.frame .read 128 8),
     cpu .bind .linuxArm p 268 4 .none,
     cpu .bind .linuxArm p 272 4 .none,
     cpu .bind .linuxArm p 276 4 .none,
     trap p 280 4 q,
     cpu .bind .linuxArm p 284 4 .none,
     cpu .bind .linuxArm p 288 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 198 2 (.frame .read 144 8),
     cpu .bind .linuxRV p 200 2 .none,
     cpu .bind .linuxRV p 202 2 .none,
     cpu .bind .linuxRV p 204 4 .none,
     trap p 208 4 q,
     cpu .bind .linuxRV p 212 2 .none,
     cpu .bind .linuxRV p 214 2 .none,
     cpu .bind .linuxRV p 216 4 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 261 5 (.frame .read 32 8),
     cpu .bind .linuxX86 p 266 3 .none,
     cpu .bind .linuxX86 p 269 4 .none,
     cpu .bind .linuxX86 p 273 5 .none,
     trap p 278 2 q,
     cpu .bind .linuxX86 p 280 6 .none,
     cpu .bind .linuxX86 p 286 2 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 328 4 (.frame .read 128 8),
     cpu .bind .macosArm p 332 4 .none,
     cpu .bind .macosArm p 336 4 .none,
     cpu .bind .macosArm p 340 4 .none,
     bridge p ⟨0x10001c5c8,[0x70,0x00,0x00,0x90,0x10,0x4a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028090⟩ 0 4 false,
     bridge p ⟨0x10001c5c8,[0x70,0x00,0x00,0x90,0x10,0x4a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028090⟩ 4 4 true,
     bridge p ⟨0x10001c5c8,[0x70,0x00,0x00,0x90,0x10,0x4a,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028090⟩ 8 4 false,
     .native none (.api 2) q,
     cpu .bind .macosArm p 344 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 359 4 (.frame .read 32 4),
     cpu .bind .macosX86 p 363 3 .none,
     cpu .bind .macosX86 p 366 4 .none,
     cpu .bind .macosX86 p 370 5 .pushReturn,
     bridge p ⟨0x10001eab4,[0xff,0x25,0xd6,0x75,0x00,0x00],0x100026090⟩ 0 6 true,
     .native none (.api 2) q,
     cpu .bind .macosX86 p 375 2 .none,
     cpu .bind .macosX86 p 377 2 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 308 4 (.frame .read 128 8),
     cpu .bind .windowsArm p 312 4 .none,
     cpu .bind .windowsArm p 316 4 .none,
     cpu .bind .windowsArm p 320 4 .none,
     bridge p ⟨0x14001dd04,[0x10,0x00,0x00,0xb0,0x10,0x0a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec10⟩ 0 4 false,
     bridge p ⟨0x14001dd04,[0x10,0x00,0x00,0xb0,0x10,0x0a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec10⟩ 4 4 true,
     bridge p ⟨0x14001dd04,[0x10,0x00,0x00,0xb0,0x10,0x0a,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec10⟩ 8 4 false,
     .native none (.api 2) q,
     cpu .bind .windowsArm p 324 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 344 3 .none,
     cpu .bind .windowsX86 p 347 5 .none,
     cpu .bind .windowsX86 p 352 5 (.frame .read 80 4),
     cpu .bind .windowsX86 p 357 5 .pushReturn,
     bridge p ⟨0x140020660,[0xff,0x25,0x42,0x15,0x00,0x00],0x140021ba8⟩ 0 6 true,
     .native none (.api 2) q,
     cpu .bind .windowsX86 p 362 2 .none,
     cpu .bind .windowsX86 p 364 2 .none]

def namePlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 292 4 .none,
     cpu .bind .linuxArm p 296 4 (.frame .write 128 4),
     cpu .bind .linuxArm p 300 4 .none,
     cpu .bind .linuxArm p 304 4 .none,
     cpu .bind .linuxArm p 308 4 .none,
     cpu .bind .linuxArm p 312 4 .none,
     trap p 316 4 q,
     cpu .bind .linuxArm p 320 4 .none,
     cpu .bind .linuxArm p 324 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 220 4 .none,
     cpu .bind .linuxRV p 224 2 (.frame .write 144 4),
     cpu .bind .linuxRV p 226 2 .none,
     cpu .bind .linuxRV p 228 2 .none,
     cpu .bind .linuxRV p 230 2 .none,
     cpu .bind .linuxRV p 232 4 .none,
     trap p 236 4 q,
     cpu .bind .linuxRV p 240 2 .none,
     cpu .bind .linuxRV p 242 2 .none,
     cpu .bind .linuxRV p 244 4 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 288 8 (.frame .write 32 4),
     cpu .bind .linuxX86 p 296 3 .none,
     cpu .bind .linuxX86 p 299 4 .none,
     cpu .bind .linuxX86 p 303 5 .none,
     cpu .bind .linuxX86 p 308 5 .none,
     trap p 313 2 q,
     cpu .bind .linuxX86 p 315 6 .none,
     cpu .bind .linuxX86 p 321 2 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 348 4 .none,
     cpu .bind .macosArm p 352 4 (.frame .write 128 4),
     cpu .bind .macosArm p 356 4 .none,
     cpu .bind .macosArm p 360 4 .none,
     cpu .bind .macosArm p 364 4 .none,
     cpu .bind .macosArm p 368 4 .none,
     bridge p ⟨0x10001c5bc,[0x70,0x00,0x00,0x90,0x10,0x46,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028088⟩ 0 4 false,
     bridge p ⟨0x10001c5bc,[0x70,0x00,0x00,0x90,0x10,0x46,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028088⟩ 4 4 true,
     bridge p ⟨0x10001c5bc,[0x70,0x00,0x00,0x90,0x10,0x46,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028088⟩ 8 4 false,
     .native none (.api 3) q,
     cpu .bind .macosArm p 372 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 379 8 (.frame .write 32 4),
     cpu .bind .macosX86 p 387 3 .none,
     cpu .bind .macosX86 p 390 4 .none,
     cpu .bind .macosX86 p 394 5 .none,
     cpu .bind .macosX86 p 399 5 .pushReturn,
     bridge p ⟨0x10001eaae,[0xff,0x25,0xd4,0x75,0x00,0x00],0x100026088⟩ 0 6 true,
     .native none (.api 3) q,
     cpu .bind .macosX86 p 404 2 .none,
     cpu .bind .macosX86 p 406 2 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 328 4 .none,
     cpu .bind .windowsArm p 332 4 (.frame .write 128 4),
     cpu .bind .windowsArm p 336 4 .none,
     cpu .bind .windowsArm p 340 4 .none,
     cpu .bind .windowsArm p 344 4 .none,
     cpu .bind .windowsArm p 348 4 .none,
     bridge p ⟨0x14001dd10,[0x10,0x00,0x00,0xb0,0x10,0x12,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec20⟩ 0 4 false,
     bridge p ⟨0x14001dd10,[0x10,0x00,0x00,0xb0,0x10,0x12,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec20⟩ 4 4 true,
     bridge p ⟨0x14001dd10,[0x10,0x00,0x00,0xb0,0x10,0x12,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec20⟩ 8 4 false,
     .native none (.api 3) q,
     cpu .bind .windowsArm p 352 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 366 8 (.frame .write 80 4),
     cpu .bind .windowsX86 p 374 3 .none,
     cpu .bind .windowsX86 p 377 5 .none,
     cpu .bind .windowsX86 p 382 5 .none,
     cpu .bind .windowsX86 p 387 5 .pushReturn,
     bridge p ⟨0x140020670,[0xff,0x25,0x42,0x15,0x00,0x00],0x140021bb8⟩ 0 6 true,
     .native none (.api 3) q,
     cpu .bind .windowsX86 p 392 2 .none,
     cpu .bind .windowsX86 p 394 2 .none]

def publishPlan (p : Key) (i : Nat) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 328 4 (.buffer .read 8 8),
     cpu .bind .linuxArm p 332 4 .none,
     cpu .bind .linuxArm p 336 4 .none,
     cpu .bind .linuxArm p 340 4 .none,
     cpu .bind .linuxArm p 344 4 (.buffer .write (16+40*i) 8),
     cpu .bind .linuxArm p 348 4 .none,
     cpu .bind .linuxArm p 352 4 .none,
     cpu .bind .linuxArm p 356 4 .none,
     .native none (.child .decode) q]
  | .linuxRV =>
    [cpu .bind .linuxRV p 248 4 (.buffer .read 8 8),
     cpu .bind .linuxRV p 252 4 .none,
     cpu .bind .linuxRV p 256 4 .none,
     cpu .bind .linuxRV p 260 2 .none,
     cpu .bind .linuxRV p 262 2 .none,
     cpu .bind .linuxRV p 264 4 (.buffer .write (16+40*i) 8),
     cpu .bind .linuxRV p 268 4 .none,
     cpu .bind .linuxRV p 272 2 .none,
     cpu .bind .linuxRV p 274 4 .none,
     .native none (.child .decode) q]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 323 4 (.buffer .read 8 8),
     cpu .bind .linuxX86 p 327 4 .none,
     cpu .bind .linuxX86 p 331 5 .none,
     cpu .bind .linuxX86 p 336 3 (.buffer .write (16+40*i) 8),
     cpu .bind .linuxX86 p 339 4 .none,
     cpu .bind .linuxX86 p 343 4 .none,
     cpu .bind .linuxX86 p 347 5 .pushReturn,
     .native none (.child .decode) q]
  | .macosArm =>
    [cpu .bind .macosArm p 376 4 (.buffer .read 8 8),
     cpu .bind .macosArm p 380 4 .none,
     cpu .bind .macosArm p 384 4 .none,
     cpu .bind .macosArm p 388 4 .none,
     cpu .bind .macosArm p 392 4 (.buffer .write (16+40*i) 8),
     cpu .bind .macosArm p 396 4 .none,
     cpu .bind .macosArm p 400 4 .none,
     cpu .bind .macosArm p 404 4 .none,
     .native none (.child .decode) q]
  | .macosX86 =>
    [cpu .bind .macosX86 p 408 4 (.buffer .read 8 8),
     cpu .bind .macosX86 p 412 4 .none,
     cpu .bind .macosX86 p 416 5 .none,
     cpu .bind .macosX86 p 421 3 (.buffer .write (16+40*i) 8),
     cpu .bind .macosX86 p 424 4 .none,
     cpu .bind .macosX86 p 428 4 .none,
     cpu .bind .macosX86 p 432 5 .pushReturn,
     .native none (.child .decode) q]
  | .windowsArm =>
    [cpu .bind .windowsArm p 356 4 (.buffer .read 8 8),
     cpu .bind .windowsArm p 360 4 .none,
     cpu .bind .windowsArm p 364 4 .none,
     cpu .bind .windowsArm p 368 4 .none,
     cpu .bind .windowsArm p 372 4 (.buffer .write (16+40*i) 8),
     cpu .bind .windowsArm p 376 4 .none,
     cpu .bind .windowsArm p 380 4 .none,
     cpu .bind .windowsArm p 384 4 .none,
     .native none (.child .decode) q]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 396 4 (.buffer .read 8 8),
     cpu .bind .windowsX86 p 400 4 .none,
     cpu .bind .windowsX86 p 404 5 .none,
     cpu .bind .windowsX86 p 409 3 (.buffer .write (16+40*i) 8),
     cpu .bind .windowsX86 p 412 4 .none,
     cpu .bind .windowsX86 p 416 5 .none,
     cpu .bind .windowsX86 p 421 5 .pushReturn,
     .native none (.child .decode) q]

def copyPlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 360 4 (.buffer .read 8 8),
     cpu .bind .linuxArm p 364 4 (.store 0 8),
     cpu .bind .linuxArm p 368 4 .none,
     cpu .bind .linuxArm p 372 4 (.buffer .write 8 8),
     cpu .bind .linuxArm p 376 4 .none,
     cpu .bind .linuxArm p 380 4 .none,
     cpu .bind .linuxArm p 384 4 .none,
     .native none (.child .decode) q]
  | .linuxRV =>
    [cpu .bind .linuxRV p 278 4 (.buffer .read 8 8),
     cpu .bind .linuxRV p 282 4 (.store 0 8),
     cpu .bind .linuxRV p 286 2 .none,
     cpu .bind .linuxRV p 288 4 (.buffer .write 8 8),
     cpu .bind .linuxRV p 292 4 .none,
     cpu .bind .linuxRV p 296 2 .none,
     cpu .bind .linuxRV p 298 4 .none,
     .native none (.child .decode) q]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 352 4 (.buffer .read 8 8),
     cpu .bind .linuxX86 p 356 4 (.store 0 8),
     cpu .bind .linuxX86 p 360 3 .none,
     cpu .bind .linuxX86 p 363 4 (.buffer .write 8 8),
     cpu .bind .linuxX86 p 367 5 .none,
     cpu .bind .linuxX86 p 372 4 .none,
     cpu .bind .linuxX86 p 376 5 .pushReturn,
     .native none (.child .decode) q]
  | .macosArm =>
    [cpu .bind .macosArm p 408 4 (.buffer .read 8 8),
     cpu .bind .macosArm p 412 4 (.store 0 8),
     cpu .bind .macosArm p 416 4 .none,
     cpu .bind .macosArm p 420 4 (.buffer .write 8 8),
     cpu .bind .macosArm p 424 4 .none,
     cpu .bind .macosArm p 428 4 .none,
     cpu .bind .macosArm p 432 4 .none,
     .native none (.child .decode) q]
  | .macosX86 =>
    [cpu .bind .macosX86 p 437 4 (.buffer .read 8 8),
     cpu .bind .macosX86 p 441 4 (.store 0 8),
     cpu .bind .macosX86 p 445 3 .none,
     cpu .bind .macosX86 p 448 4 (.buffer .write 8 8),
     cpu .bind .macosX86 p 452 5 .none,
     cpu .bind .macosX86 p 457 4 .none,
     cpu .bind .macosX86 p 461 5 .pushReturn,
     .native none (.child .decode) q]
  | .windowsArm =>
    [cpu .bind .windowsArm p 388 4 (.buffer .read 8 8),
     cpu .bind .windowsArm p 392 4 (.store 0 8),
     cpu .bind .windowsArm p 396 4 .none,
     cpu .bind .windowsArm p 400 4 (.buffer .write 8 8),
     cpu .bind .windowsArm p 404 4 .none,
     cpu .bind .windowsArm p 408 4 .none,
     cpu .bind .windowsArm p 412 4 .none,
     .native none (.child .decode) q]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 426 4 (.buffer .read 8 8),
     cpu .bind .windowsX86 p 430 4 (.store 0 8),
     cpu .bind .windowsX86 p 434 3 .none,
     cpu .bind .windowsX86 p 437 4 (.buffer .write 8 8),
     cpu .bind .windowsX86 p 441 5 .none,
     cpu .bind .windowsX86 p 446 5 .none,
     cpu .bind .windowsX86 p 451 5 .pushReturn,
     .native none (.child .decode) q]

def successPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 388 4 .none,
     cpu .bind .linuxArm p 392 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 302 2 .none,
     cpu .bind .linuxRV p 304 2 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 381 5 .none,
     cpu .bind .linuxX86 p 386 2 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 436 4 .none,
     cpu .bind .macosArm p 440 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 466 5 .none,
     cpu .bind .macosX86 p 471 2 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 416 4 .none,
     cpu .bind .windowsArm p 420 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 456 5 .none,
     cpu .bind .windowsX86 p 461 2 .none]

def closePlan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 396 4 (.store 8 8),
     cpu .bind .linuxArm p 400 4 .none,
     cpu .bind .linuxArm p 404 4 .none,
     trap p 408 4 q,
     cpu .bind .linuxArm p 412 4 (.store 16 8)]
  | .linuxRV =>
    [cpu .bind .linuxRV p 306 4 (.store 8 8),
     cpu .bind .linuxRV p 310 2 .none,
     cpu .bind .linuxRV p 312 4 .none,
     trap p 316 4 q,
     cpu .bind .linuxRV p 320 4 (.store 16 8)]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 388 5 (.store 8 8),
     cpu .bind .linuxX86 p 393 3 .none,
     cpu .bind .linuxX86 p 396 5 .none,
     trap p 401 2 q,
     cpu .bind .linuxX86 p 403 5 (.store 16 8)]
  | .macosArm =>
    [cpu .bind .macosArm p 444 4 (.store 8 8),
     cpu .bind .macosArm p 448 4 .none,
     cpu .bind .macosArm p 452 4 .none,
     bridge p ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩ 0 4 false,
     bridge p ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩ 4 4 true,
     bridge p ⟨0x10001c574,[0x70,0x00,0x00,0x90,0x10,0x2e,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028058⟩ 8 4 false,
     .native none (.api 4) q,
     cpu .bind .macosArm p 456 4 (.store 16 4)]
  | .macosX86 =>
    [cpu .bind .macosX86 p 473 5 (.store 8 8),
     cpu .bind .macosX86 p 478 3 .none,
     cpu .bind .macosX86 p 481 5 .pushReturn,
     bridge p ⟨0x10001ea8a,[0xff,0x25,0xc8,0x75,0x00,0x00],0x100026058⟩ 0 6 true,
     .native none (.api 4) q,
     cpu .bind .macosX86 p 486 5 (.store 16 4)]
  | .windowsArm =>
    [cpu .bind .windowsArm p 424 4 (.store 8 8),
     cpu .bind .windowsArm p 428 4 .none,
     cpu .bind .windowsArm p 432 4 .none,
     bridge p ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩ 0 4 false,
     bridge p ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩ 4 4 true,
     bridge p ⟨0x14001dd1c,[0x10,0x00,0x00,0xb0,0x10,0x0e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec18⟩ 8 4 false,
     .native none (.api 4) q,
     cpu .bind .windowsArm p 436 4 (.store 16 4)]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 463 5 (.store 8 8),
     cpu .bind .windowsX86 p 468 3 .none,
     cpu .bind .windowsX86 p 471 5 .pushReturn,
     bridge p ⟨0x140020680,[0xff,0x25,0x2a,0x15,0x00,0x00],0x140021bb0⟩ 0 6 true,
     .native none (.api 4) q,
     cpu .bind .windowsX86 p 476 5 (.store 16 4)]

def failurePlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 416 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 324 2 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 408 5 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 460 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 491 5 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 448 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 491 5 .none]

def finishPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 420 4 (.frame .read 80 16),
     cpu .bind .linuxArm p 424 4 (.frame .read 64 16),
     cpu .bind .linuxArm p 428 4 (.frame .read 48 16),
     cpu .bind .linuxArm p 432 4 (.frame .read 32 16),
     cpu .bind .linuxArm p 436 4 (.frame .read 16 16),
     cpu .bind .linuxArm p 440 4 (.frame .read 0 16),
     cpu .bind .linuxArm p 444 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 326 2 (.frame .read 0 8),
     cpu .bind .linuxRV p 328 2 (.frame .read 8 8),
     cpu .bind .linuxRV p 330 2 (.frame .read 16 8),
     cpu .bind .linuxRV p 332 2 (.frame .read 24 8),
     cpu .bind .linuxRV p 334 2 (.frame .read 32 8),
     cpu .bind .linuxRV p 336 2 (.frame .read 40 8),
     cpu .bind .linuxRV p 338 2 (.frame .read 48 8),
     cpu .bind .linuxRV p 340 2 (.frame .read 56 8),
     cpu .bind .linuxRV p 342 2 (.frame .read 64 8),
     cpu .bind .linuxRV p 344 2 (.frame .read 72 8),
     cpu .bind .linuxRV p 346 2 (.frame .read 80 8),
     cpu .bind .linuxRV p 348 2 (.frame .read 88 8),
     cpu .bind .linuxRV p 350 2 (.frame .read 96 8),
     cpu .bind .linuxRV p 352 2 .none,
     cpu .bind .linuxRV p 354 2 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 413 4 .none,
     cpu .bind .linuxX86 p 417 2 (.frame .read 56 8),
     cpu .bind .linuxX86 p 419 2 (.frame .read 64 8),
     cpu .bind .linuxX86 p 421 2 (.frame .read 72 8),
     cpu .bind .linuxX86 p 423 2 (.frame .read 80 8),
     cpu .bind .linuxX86 p 425 1 (.frame .read 88 8),
     cpu .bind .linuxX86 p 426 1 (.frame .read 96 8),
     cpu .bind .linuxX86 p 427 1 .popReturn]
  | .macosArm =>
    [cpu .bind .macosArm p 464 4 (.frame .read 80 16),
     cpu .bind .macosArm p 468 4 (.frame .read 64 16),
     cpu .bind .macosArm p 472 4 (.frame .read 48 16),
     cpu .bind .macosArm p 476 4 (.frame .read 32 16),
     cpu .bind .macosArm p 480 4 (.frame .read 16 16),
     cpu .bind .macosArm p 484 4 (.frame .read 0 16),
     cpu .bind .macosArm p 488 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 496 4 .none,
     cpu .bind .macosX86 p 500 2 (.frame .read 56 8),
     cpu .bind .macosX86 p 502 2 (.frame .read 64 8),
     cpu .bind .macosX86 p 504 2 (.frame .read 72 8),
     cpu .bind .macosX86 p 506 2 (.frame .read 80 8),
     cpu .bind .macosX86 p 508 1 (.frame .read 88 8),
     cpu .bind .macosX86 p 509 1 (.frame .read 96 8),
     cpu .bind .macosX86 p 510 1 .popReturn]
  | .windowsArm =>
    [cpu .bind .windowsArm p 452 4 (.frame .read 80 16),
     cpu .bind .windowsArm p 456 4 (.frame .read 64 16),
     cpu .bind .windowsArm p 460 4 (.frame .read 48 16),
     cpu .bind .windowsArm p 464 4 (.frame .read 32 16),
     cpu .bind .windowsArm p 468 4 (.frame .read 16 16),
     cpu .bind .windowsArm p 472 4 (.frame .read 0 16),
     cpu .bind .windowsArm p 476 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 496 4 .none,
     cpu .bind .windowsX86 p 500 2 (.frame .read 88 8),
     cpu .bind .windowsX86 p 502 2 (.frame .read 96 8),
     cpu .bind .windowsX86 p 504 2 (.frame .read 104 8),
     cpu .bind .windowsX86 p 506 2 (.frame .read 112 8),
     cpu .bind .windowsX86 p 508 1 (.frame .read 120 8),
     cpu .bind .windowsX86 p 509 1 (.frame .read 128 8),
     cpu .bind .windowsX86 p 510 1 .popReturn]

def socket4Plan (p : Key) (q : Query) : Profile → List Action
  | .linuxArm =>
    [cpu .bind .linuxArm p 80 4 (.request 0 8),
     cpu .bind .linuxArm p 84 4 .none,
     cpu .bind .linuxArm p 88 4 .none,
     cpu .bind .linuxArm p 92 4 .none,
     cpu .bind .linuxArm p 96 4 .none,
     cpu .bind .linuxArm p 100 4 .none,
     cpu .bind .linuxArm p 104 4 .none,
     cpu .bind .linuxArm p 108 4 .none,
     cpu .bind .linuxArm p 112 4 .none,
     trap p 116 4 q,
     cpu .bind .linuxArm p 120 4 .none,
     cpu .bind .linuxArm p 124 4 .none]
  | .linuxRV =>
    [cpu .bind .linuxRV p 68 4 (.request 0 8),
     cpu .bind .linuxRV p 72 2 .none,
     cpu .bind .linuxRV p 74 2 .none,
     cpu .bind .linuxRV p 76 4 .none,
     cpu .bind .linuxRV p 82 4 .none,
     cpu .bind .linuxRV p 86 4 .none,
     cpu .bind .linuxRV p 90 2 .none,
     cpu .bind .linuxRV p 92 4 .none,
     trap p 96 4 q,
     cpu .bind .linuxRV p 100 2 .none,
     cpu .bind .linuxRV p 102 2 .none,
     cpu .bind .linuxRV p 104 4 .none]
  | .linuxX86 =>
    [cpu .bind .linuxX86 p 73 5 .none,
     cpu .bind .linuxX86 p 78 5 .none,
     cpu .bind .linuxX86 p 83 5 (.request 0 8),
     cpu .bind .linuxX86 p 88 3 .none,
     cpu .bind .linuxX86 p 91 5 .none,
     cpu .bind .linuxX86 p 96 2 .none,
     cpu .bind .linuxX86 p 98 5 .none,
     trap p 103 2 q,
     cpu .bind .linuxX86 p 105 6 .none,
     cpu .bind .linuxX86 p 111 6 .none]
  | .macosArm =>
    [cpu .bind .macosArm p 80 4 (.request 0 8),
     cpu .bind .macosArm p 84 4 .none,
     cpu .bind .macosArm p 88 4 .none,
     cpu .bind .macosArm p 92 4 .none,
     cpu .bind .macosArm p 96 4 .none,
     cpu .bind .macosArm p 100 4 .none,
     cpu .bind .macosArm p 104 4 .none,
     cpu .bind .macosArm p 108 4 .none,
     bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 0 4 false,
     bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 4 4 true,
     bridge p ⟨0x10001c5e0,[0x70,0x00,0x00,0x90,0x10,0x52,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x1000280a0⟩ 8 4 false,
     .native none (.api 0) q,
     cpu .bind .macosArm p 112 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 73 5 .none,
     cpu .bind .macosX86 p 78 5 .none,
     cpu .bind .macosX86 p 83 5 (.request 0 8),
     cpu .bind .macosX86 p 88 3 .none,
     cpu .bind .macosX86 p 91 5 .none,
     cpu .bind .macosX86 p 96 2 .none,
     cpu .bind .macosX86 p 98 5 .pushReturn,
     bridge p ⟨0x10001eac0,[0xff,0x25,0xda,0x75,0x00,0x00],0x1000260a0⟩ 0 6 true,
     .native none (.api 0) q,
     cpu .bind .macosX86 p 103 2 .none,
     cpu .bind .macosX86 p 105 6 .none]
  | .windowsArm =>
    [cpu .bind .windowsArm p 88 4 .none,
     cpu .bind .windowsArm p 92 4 (.store 32 8),
     cpu .bind .windowsArm p 96 4 (.request 0 8),
     cpu .bind .windowsArm p 100 4 .none,
     cpu .bind .windowsArm p 104 4 .none,
     cpu .bind .windowsArm p 108 4 .none,
     cpu .bind .windowsArm p 112 4 .none,
     cpu .bind .windowsArm p 116 4 .none,
     cpu .bind .windowsArm p 120 4 .none,
     cpu .bind .windowsArm p 124 4 .none,
     bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 0 4 false,
     bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 4 4 true,
     bridge p ⟨0x14001dce0,[0x10,0x00,0x00,0xb0,0x10,0x26,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec48⟩ 8 4 false,
     .native none (.api 0) q,
     cpu .bind .windowsArm p 128 4 .none,
     cpu .bind .windowsArm p 132 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 86 9 (.store 32 8),
     cpu .bind .windowsX86 p 95 5 .none,
     cpu .bind .windowsX86 p 100 5 .none,
     cpu .bind .windowsX86 p 105 5 (.request 0 8),
     cpu .bind .windowsX86 p 110 3 .none,
     cpu .bind .windowsX86 p 113 5 .none,
     cpu .bind .windowsX86 p 118 6 .none,
     cpu .bind .windowsX86 p 124 5 .pushReturn,
     bridge p ⟨0x140020630,[0xff,0x25,0xaa,0x15,0x00,0x00],0x140021be0⟩ 0 6 true,
     .native none (.api 0) q,
     cpu .bind .windowsX86 p 129 4 .none,
     cpu .bind .windowsX86 p 133 6 .none]

def modePlan (p : Key) (q : Query) : Profile → List Action
  | .macosArm =>
    [cpu .bind .macosArm p 120 4 (.frame .write 96 8),
     cpu .bind .macosArm p 124 4 .none,
     cpu .bind .macosArm p 128 4 (.frame .write 104 8),
     cpu .bind .macosArm p 132 4 .none,
     cpu .bind .macosArm p 136 4 (.frame .write 112 8),
     cpu .bind .macosArm p 140 4 .none,
     cpu .bind .macosArm p 144 4 .none,
     cpu .bind .macosArm p 148 4 .none,
     .native none (.child .fcntl) q,
     cpu .bind .macosArm p 152 4 .none,
     cpu .bind .macosArm p 156 4 (.frame .read 120 8),
     cpu .bind .macosArm p 160 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 114 4 (.frame .write 0 8),
     cpu .bind .macosX86 p 118 9 (.frame .write 8 8),
     cpu .bind .macosX86 p 127 9 (.frame .write 16 8),
     cpu .bind .macosX86 p 136 4 .none,
     cpu .bind .macosX86 p 140 5 .none,
     cpu .bind .macosX86 p 145 5 .pushReturn,
     .native none (.child .fcntl) q,
     cpu .bind .macosX86 p 150 3 .none,
     cpu .bind .macosX86 p 153 6 .none,
     cpu .bind .macosX86 p 159 6 (.frame .read 24 8),
     cpu .bind .macosX86 p 165 6 .none]
  | _ => []

def flagPlan (p : Key) (q : Query) : Profile → List Action
  | .macosArm =>
    [cpu .bind .macosArm p 164 4 .none,
     cpu .bind .macosArm p 168 4 (.frame .write 104 8),
     cpu .bind .macosArm p 172 4 .none,
     cpu .bind .macosArm p 176 4 (.frame .write 112 8),
     cpu .bind .macosArm p 180 4 .none,
     cpu .bind .macosArm p 184 4 .none,
     cpu .bind .macosArm p 188 4 .none,
     .native none (.child .fcntl) q,
     cpu .bind .macosArm p 192 4 .none,
     cpu .bind .macosArm p 196 4 (.frame .read 120 8),
     cpu .bind .macosArm p 200 4 .none]
  | .macosX86 =>
    [cpu .bind .macosX86 p 171 9 (.frame .write 8 8),
     cpu .bind .macosX86 p 180 9 (.frame .write 16 8),
     cpu .bind .macosX86 p 189 4 .none,
     cpu .bind .macosX86 p 193 5 .none,
     cpu .bind .macosX86 p 198 5 .pushReturn,
     .native none (.child .fcntl) q,
     cpu .bind .macosX86 p 203 3 .none,
     cpu .bind .macosX86 p 206 6 .none,
     cpu .bind .macosX86 p 212 6 (.frame .read 24 8),
     cpu .bind .macosX86 p 218 6 .none]
  | _ => []

def startupPlan (p : Key) (q : Query) : Profile → List Action
  | .windowsArm =>
    [cpu .bind .windowsArm p 80 4 .none,
     .native none (.child .startup) q,
     cpu .bind .windowsArm p 84 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 73 5 .pushReturn,
     .native none (.child .startup) q,
     cpu .bind .windowsX86 p 78 2 .none,
     cpu .bind .windowsX86 p 80 6 .none]
  | _ => []

def ioctlPlan (p : Key) (q : Query) : Profile → List Action
  | .windowsArm =>
    [cpu .bind .windowsArm p 140 4 .none,
     cpu .bind .windowsArm p 144 4 (.frame .write 136 4),
     cpu .bind .windowsArm p 148 4 .none,
     cpu .bind .windowsArm p 152 4 .none,
     cpu .bind .windowsArm p 156 4 .none,
     cpu .bind .windowsArm p 160 4 .none,
     bridge p ⟨0x14001dcec,[0x10,0x00,0x00,0xb0,0x10,0x16,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec28⟩ 0 4 false,
     bridge p ⟨0x14001dcec,[0x10,0x00,0x00,0xb0,0x10,0x16,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec28⟩ 4 4 true,
     bridge p ⟨0x14001dcec,[0x10,0x00,0x00,0xb0,0x10,0x16,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec28⟩ 8 4 false,
     .native none (.api 6) q,
     cpu .bind .windowsArm p 164 4 .none]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 142 8 (.frame .write 84 4),
     cpu .bind .windowsX86 p 150 3 .none,
     cpu .bind .windowsX86 p 153 5 .none,
     cpu .bind .windowsX86 p 158 5 .none,
     cpu .bind .windowsX86 p 163 5 .pushReturn,
     bridge p ⟨0x140020640,[0xff,0x25,0x7a,0x15,0x00,0x00],0x140021bc0⟩ 0 6 true,
     .native none (.api 6) q,
     cpu .bind .windowsX86 p 168 2 .none,
     cpu .bind .windowsX86 p 170 6 .none]
  | _ => []

def resetPlan (p : Key) (q : Query) : Profile → List Action
  | .windowsArm =>
    [cpu .bind .windowsArm p 168 4 (.frame .write 96 8),
     cpu .bind .windowsArm p 172 4 .none,
     cpu .bind .windowsArm p 176 4 .none,
     cpu .bind .windowsArm p 180 4 .none,
     .native none (.child .reset) q]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 176 5 (.frame .write 48 8),
     cpu .bind .windowsX86 p 181 5 .none,
     cpu .bind .windowsX86 p 186 5 .none,
     cpu .bind .windowsX86 p 191 5 .pushReturn,
     .native none (.child .reset) q]
  | _ => []

def cleanupPlan (p : Key) (q : Query) : Profile → List Action
  | .windowsArm =>
    [cpu .bind .windowsArm p 440 4 .none,
     bridge p ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩ 0 4 false,
     bridge p ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩ 4 4 true,
     bridge p ⟨0x14001dd28,[0x10,0x00,0x00,0xb0,0x10,0xfa,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebf0⟩ 8 4 false,
     .native none (.api 5) q,
     cpu .bind .windowsArm p 444 4 (.store 24 4)]
  | .windowsX86 =>
    [cpu .bind .windowsX86 p 481 5 .pushReturn,
     bridge p ⟨0x140020690,[0xff,0x25,0xf2,0x14,0x00,0x00],0x140021b88⟩ 0 6 true,
     .native none (.api 5) q,
     cpu .bind .windowsX86 p 486 5 (.store 24 4)]
  | _ => []


open Quic.ShellSockaddr (Family)
open Quic.ShellBind (Outcome)

def one (a : Profile) (p : Key) (i : Nat) (f : Family) (o : Outcome) (q : Query) :=
  match q with
  | .encode _ => encodePlan p q a
  | .decode _ (some _) => publishPlan p i q a
  | .decode _ none => copyPlan p q a
  | .provider r =>
    match r with
    | .startup _ => startupPlan p q a
    | .socket .. =>
      (if f = Family.ipv4 then socket4Plan p q a else socketPlan p q a) ++
        (if o = Outcome.socketFailed then [] else savedPlan p a)
    | .ioctl .. => ioctlPlan p q a
    | .fcntl arg => if arg.command = 4 then modePlan p q a else flagPlan p q a
    | .reset _ => resetPlan p q a
    | .option _ level key _ =>
      if level = 41 then familyPlan p a ++ onlyPlan p q a
      else if key = 8 ∨ key = 0x1002 then
        (if f = Family.ipv4 then familyPlan p a else []) ++ recvPlan p q a
      else sendPlan p q a
    | .bind .. => attachPlan p q a
    | .name .. => namePlan p q a
    | .close .. => closePlan p q a
    | .cleanup => cleanupPlan p q a

def finalStatus (a : Profile) (p : Key) : Outcome → List Action
  | .full => []
  | .bound _ => successPlan p a
  | _ => failurePlan p a

def plan (a : Profile) (p : Key) (i : Nat) (f : Family) (qs : List Query) (o : Outcome) :=
  beginPlan p a ++ (if o = .full then [] else initializePlan p a) ++
  qs.flatMap (one a p i f o) ++ finalStatus a p o ++ finishPlan p a

end Quic.ShellUDP.Bind
