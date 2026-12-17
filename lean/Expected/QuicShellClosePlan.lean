import Expected.QuicShellCloseModel

namespace Quic.ShellClose
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access)
open Quic.Put24.Contract (Profile)

inductive Operand where
  | none
  | frame (rw : Access) (off width : Nat)
  | count (rw : Access) (width : Nat)
  | slot (rw : Access) (off width : Nat)
  | pushReturn
  | popReturn

def Operand.data (a : Profile) (p : Key) (i : Nat) : Operand → List (Access × Address × Nat)
  | .none => []
  | .frame rw off w => [(rw,plus (p.frame a) off,w)]
  | .count rw w => [(rw,p.ctx+8,w)]
  | .slot rw off w => [(rw,plus p.ctx (16+40*i+off),w)]
  | .pushReturn => [(.write,p.frame a-8,8)]
  | .popReturn => [(.read,p.sp,8)]

def cpu (a : Profile) (p : Key) (i off width : Nat) (d : Operand) : Action :=
  .cpu ⟨plus p.entry off,width,d.data a p i⟩

def bridge (p : Key) (t : Stub) (off width : Nat) (load : Bool) : Action :=
  .cpu ⟨plus (t.thunk+p.slide) off,width,
    if load then [(.read,t.slot+p.slide,8)] else []⟩

def trap (p : Key) (off width : Nat) (fd : Word) : Action :=
  .native (some ⟨plus p.entry off,width,[]⟩) (.close fd)


def headPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .linuxArm p 0 0 4 (.frame .write 0 16),
     cpu .linuxArm p 0 4 4 .none,
     cpu .linuxArm p 0 8 4 (.frame .write 16 16),
     cpu .linuxArm p 0 12 4 (.frame .write 32 16),
     cpu .linuxArm p 0 16 4 (.frame .write 48 16),
     cpu .linuxArm p 0 20 4 (.frame .write 64 16),
     cpu .linuxArm p 0 24 4 (.frame .write 80 16),
     cpu .linuxArm p 0 28 4 .none,
     cpu .linuxArm p 0 32 4 (.count .read 8),
     cpu .linuxArm p 0 36 4 .none,
     cpu .linuxArm p 0 40 4 .none]
  | .linuxRV =>
    [cpu .linuxRV p 0 0 2 .none,
     cpu .linuxRV p 0 2 2 (.frame .write 0 8),
     cpu .linuxRV p 0 4 2 (.frame .write 8 8),
     cpu .linuxRV p 0 6 2 (.frame .write 16 8),
     cpu .linuxRV p 0 8 2 (.frame .write 24 8),
     cpu .linuxRV p 0 10 2 (.frame .write 32 8),
     cpu .linuxRV p 0 12 2 (.frame .write 40 8),
     cpu .linuxRV p 0 14 2 (.frame .write 48 8),
     cpu .linuxRV p 0 16 2 (.frame .write 56 8),
     cpu .linuxRV p 0 18 2 (.frame .write 64 8),
     cpu .linuxRV p 0 20 2 (.frame .write 72 8),
     cpu .linuxRV p 0 22 2 (.frame .write 80 8),
     cpu .linuxRV p 0 24 2 (.frame .write 88 8),
     cpu .linuxRV p 0 26 2 (.frame .write 96 8),
     cpu .linuxRV p 0 28 2 .none,
     cpu .linuxRV p 0 30 4 (.count .read 8),
     cpu .linuxRV p 0 34 4 .none,
     cpu .linuxRV p 0 38 4 .none]
  | .linuxX86 =>
    [cpu .linuxX86 p 0 0 1 (.frame .write 48 8),
     cpu .linuxX86 p 0 1 1 (.frame .write 40 8),
     cpu .linuxX86 p 0 2 2 (.frame .write 32 8),
     cpu .linuxX86 p 0 4 2 (.frame .write 24 8),
     cpu .linuxX86 p 0 6 2 (.frame .write 16 8),
     cpu .linuxX86 p 0 8 2 (.frame .write 8 8),
     cpu .linuxX86 p 0 10 4 .none,
     cpu .linuxX86 p 0 14 3 .none,
     cpu .linuxX86 p 0 17 3 (.count .read 4),
     cpu .linuxX86 p 0 20 4 .none,
     cpu .linuxX86 p 0 24 2 .none,
     cpu .linuxX86 p 0 26 2 .none]
  | .macosArm =>
    [cpu .macosArm p 0 0 4 (.frame .write 0 16),
     cpu .macosArm p 0 4 4 .none,
     cpu .macosArm p 0 8 4 (.frame .write 16 16),
     cpu .macosArm p 0 12 4 (.frame .write 32 16),
     cpu .macosArm p 0 16 4 (.frame .write 48 16),
     cpu .macosArm p 0 20 4 (.frame .write 64 16),
     cpu .macosArm p 0 24 4 (.frame .write 80 16),
     cpu .macosArm p 0 28 4 .none,
     cpu .macosArm p 0 32 4 (.count .read 8),
     cpu .macosArm p 0 36 4 .none,
     cpu .macosArm p 0 40 4 .none]
  | .macosX86 =>
    [cpu .macosX86 p 0 0 1 (.frame .write 48 8),
     cpu .macosX86 p 0 1 1 (.frame .write 40 8),
     cpu .macosX86 p 0 2 2 (.frame .write 32 8),
     cpu .macosX86 p 0 4 2 (.frame .write 24 8),
     cpu .macosX86 p 0 6 2 (.frame .write 16 8),
     cpu .macosX86 p 0 8 2 (.frame .write 8 8),
     cpu .macosX86 p 0 10 4 .none,
     cpu .macosX86 p 0 14 3 .none,
     cpu .macosX86 p 0 17 3 (.count .read 4),
     cpu .macosX86 p 0 20 4 .none,
     cpu .macosX86 p 0 24 2 .none,
     cpu .macosX86 p 0 26 2 .none]
  | .windowsArm =>
    [cpu .windowsArm p 0 0 4 (.frame .write 0 16),
     cpu .windowsArm p 0 4 4 .none,
     cpu .windowsArm p 0 8 4 (.frame .write 16 16),
     cpu .windowsArm p 0 12 4 (.frame .write 32 16),
     cpu .windowsArm p 0 16 4 (.frame .write 48 16),
     cpu .windowsArm p 0 20 4 (.frame .write 64 16),
     cpu .windowsArm p 0 24 4 (.frame .write 80 16),
     cpu .windowsArm p 0 28 4 .none,
     cpu .windowsArm p 0 32 4 (.count .read 8),
     cpu .windowsArm p 0 36 4 .none,
     cpu .windowsArm p 0 40 4 .none]
  | .windowsX86 =>
    [cpu .windowsX86 p 0 0 1 (.frame .write 80 8),
     cpu .windowsX86 p 0 1 1 (.frame .write 72 8),
     cpu .windowsX86 p 0 2 2 (.frame .write 64 8),
     cpu .windowsX86 p 0 4 2 (.frame .write 56 8),
     cpu .windowsX86 p 0 6 2 (.frame .write 48 8),
     cpu .windowsX86 p 0 8 2 (.frame .write 40 8),
     cpu .windowsX86 p 0 10 4 .none,
     cpu .windowsX86 p 0 14 3 .none,
     cpu .windowsX86 p 0 17 3 (.count .read 4),
     cpu .windowsX86 p 0 20 4 .none,
     cpu .windowsX86 p 0 24 2 .none,
     cpu .windowsX86 p 0 26 2 .none]

def onePlan (p : Key) (i : Nat) (fd : Word) : Profile → List Action
  | .linuxArm =>
    [cpu .linuxArm p i 44 4 (.slot .read 0 8),
     cpu .linuxArm p i 48 4 .none,
     trap p 52 4 fd,
     cpu .linuxArm p i 56 4 (.slot .write 8 8),
     cpu .linuxArm p i 60 4 .none,
     cpu .linuxArm p i 64 4 .none,
     cpu .linuxArm p i 68 4 .none]
  | .linuxRV =>
    [cpu .linuxRV p i 42 4 (.slot .read 0 8),
     cpu .linuxRV p i 46 4 .none,
     trap p 50 4 fd,
     cpu .linuxRV p i 54 4 (.slot .write 8 8),
     cpu .linuxRV p i 58 4 .none,
     cpu .linuxRV p i 62 2 .none,
     cpu .linuxRV p i 64 4 .none]
  | .linuxX86 =>
    [cpu .linuxX86 p i 28 3 (.slot .read 0 8),
     cpu .linuxX86 p i 31 5 .none,
     trap p 36 2 fd,
     cpu .linuxX86 p i 38 4 (.slot .write 8 8),
     cpu .linuxX86 p i 42 4 .none,
     cpu .linuxX86 p i 46 2 .none,
     cpu .linuxX86 p i 48 2 .none]
  | .macosArm =>
    [cpu .macosArm p i 44 4 (.slot .read 0 8),
     cpu .macosArm p i 48 4 .none,
     bridge p ((image .macosArm).imports[0]!) 0 4 false,
     bridge p ((image .macosArm).imports[0]!) 4 4 true,
     bridge p ((image .macosArm).imports[0]!) 8 4 false,
     .native none (.close fd),
     cpu .macosArm p i 52 4 (.slot .write 8 4),
     cpu .macosArm p i 56 4 .none,
     cpu .macosArm p i 60 4 .none,
     cpu .macosArm p i 64 4 .none]
  | .macosX86 =>
    [cpu .macosX86 p i 28 3 (.slot .read 0 8),
     cpu .macosX86 p i 31 5 .pushReturn,
     bridge p ((image .macosX86).imports[0]!) 0 6 true,
     .native none (.close fd),
     cpu .macosX86 p i 36 3 (.slot .write 8 4),
     cpu .macosX86 p i 39 4 .none,
     cpu .macosX86 p i 43 2 .none,
     cpu .macosX86 p i 45 2 .none]
  | .windowsArm =>
    [cpu .windowsArm p i 44 4 (.slot .read 0 8),
     cpu .windowsArm p i 48 4 .none,
     bridge p ((image .windowsArm).imports[0]!) 0 4 false,
     bridge p ((image .windowsArm).imports[0]!) 4 4 true,
     bridge p ((image .windowsArm).imports[0]!) 8 4 false,
     .native none (.close fd),
     cpu .windowsArm p i 52 4 (.slot .write 8 4),
     cpu .windowsArm p i 56 4 .none,
     bridge p ((image .windowsArm).imports[1]!) 0 4 false,
     bridge p ((image .windowsArm).imports[1]!) 4 4 true,
     bridge p ((image .windowsArm).imports[1]!) 8 4 false,
     .native none .cleanup,
     cpu .windowsArm p i 60 4 (.slot .write 12 4),
     cpu .windowsArm p i 64 4 .none,
     cpu .windowsArm p i 68 4 .none,
     cpu .windowsArm p i 72 4 .none]
  | .windowsX86 =>
    [cpu .windowsX86 p i 28 3 (.slot .read 0 8),
     cpu .windowsX86 p i 31 5 .pushReturn,
     bridge p ((image .windowsX86).imports[0]!) 0 6 true,
     .native none (.close fd),
     cpu .windowsX86 p i 36 3 (.slot .write 8 4),
     cpu .windowsX86 p i 39 5 .pushReturn,
     bridge p ((image .windowsX86).imports[1]!) 0 6 true,
     .native none .cleanup,
     cpu .windowsX86 p i 44 3 (.slot .write 12 4),
     cpu .windowsX86 p i 47 4 .none,
     cpu .windowsX86 p i 51 2 .none,
     cpu .windowsX86 p i 53 2 .none]

def endPlan (p : Key) : Profile → List Action
  | .linuxArm =>
    [cpu .linuxArm p 0 72 4 (.count .write 8),
     cpu .linuxArm p 0 76 4 .none,
     cpu .linuxArm p 0 80 4 (.frame .read 80 16),
     cpu .linuxArm p 0 84 4 (.frame .read 64 16),
     cpu .linuxArm p 0 88 4 (.frame .read 48 16),
     cpu .linuxArm p 0 92 4 (.frame .read 32 16),
     cpu .linuxArm p 0 96 4 (.frame .read 16 16),
     cpu .linuxArm p 0 100 4 (.frame .read 0 16),
     cpu .linuxArm p 0 104 4 .none]
  | .linuxRV =>
    [cpu .linuxRV p 0 68 4 (.count .write 8),
     cpu .linuxRV p 0 72 2 .none,
     cpu .linuxRV p 0 74 2 (.frame .read 0 8),
     cpu .linuxRV p 0 76 2 (.frame .read 8 8),
     cpu .linuxRV p 0 78 2 (.frame .read 16 8),
     cpu .linuxRV p 0 80 2 (.frame .read 24 8),
     cpu .linuxRV p 0 82 2 (.frame .read 32 8),
     cpu .linuxRV p 0 84 2 (.frame .read 40 8),
     cpu .linuxRV p 0 86 2 (.frame .read 48 8),
     cpu .linuxRV p 0 88 2 (.frame .read 56 8),
     cpu .linuxRV p 0 90 2 (.frame .read 64 8),
     cpu .linuxRV p 0 92 2 (.frame .read 72 8),
     cpu .linuxRV p 0 94 2 (.frame .read 80 8),
     cpu .linuxRV p 0 96 2 (.frame .read 88 8),
     cpu .linuxRV p 0 98 2 (.frame .read 96 8),
     cpu .linuxRV p 0 100 2 .none,
     cpu .linuxRV p 0 102 2 .none]
  | .linuxX86 =>
    [cpu .linuxX86 p 0 50 2 .none,
     cpu .linuxX86 p 0 52 5 (.count .write 8),
     cpu .linuxX86 p 0 57 4 .none,
     cpu .linuxX86 p 0 61 2 (.frame .read 8 8),
     cpu .linuxX86 p 0 63 2 (.frame .read 16 8),
     cpu .linuxX86 p 0 65 2 (.frame .read 24 8),
     cpu .linuxX86 p 0 67 2 (.frame .read 32 8),
     cpu .linuxX86 p 0 69 1 (.frame .read 40 8),
     cpu .linuxX86 p 0 70 1 (.frame .read 48 8),
     cpu .linuxX86 p 0 71 1 .popReturn]
  | .macosArm =>
    [cpu .macosArm p 0 68 4 (.count .write 8),
     cpu .macosArm p 0 72 4 .none,
     cpu .macosArm p 0 76 4 (.frame .read 80 16),
     cpu .macosArm p 0 80 4 (.frame .read 64 16),
     cpu .macosArm p 0 84 4 (.frame .read 48 16),
     cpu .macosArm p 0 88 4 (.frame .read 32 16),
     cpu .macosArm p 0 92 4 (.frame .read 16 16),
     cpu .macosArm p 0 96 4 (.frame .read 0 16),
     cpu .macosArm p 0 100 4 .none]
  | .macosX86 =>
    [cpu .macosX86 p 0 47 2 .none,
     cpu .macosX86 p 0 49 5 (.count .write 8),
     cpu .macosX86 p 0 54 4 .none,
     cpu .macosX86 p 0 58 2 (.frame .read 8 8),
     cpu .macosX86 p 0 60 2 (.frame .read 16 8),
     cpu .macosX86 p 0 62 2 (.frame .read 24 8),
     cpu .macosX86 p 0 64 2 (.frame .read 32 8),
     cpu .macosX86 p 0 66 1 (.frame .read 40 8),
     cpu .macosX86 p 0 67 1 (.frame .read 48 8),
     cpu .macosX86 p 0 68 1 .popReturn]
  | .windowsArm =>
    [cpu .windowsArm p 0 76 4 (.count .write 8),
     cpu .windowsArm p 0 80 4 .none,
     cpu .windowsArm p 0 84 4 (.frame .read 80 16),
     cpu .windowsArm p 0 88 4 (.frame .read 64 16),
     cpu .windowsArm p 0 92 4 (.frame .read 48 16),
     cpu .windowsArm p 0 96 4 (.frame .read 32 16),
     cpu .windowsArm p 0 100 4 (.frame .read 16 16),
     cpu .windowsArm p 0 104 4 (.frame .read 0 16),
     cpu .windowsArm p 0 108 4 .none]
  | .windowsX86 =>
    [cpu .windowsX86 p 0 55 2 .none,
     cpu .windowsX86 p 0 57 5 (.count .write 8),
     cpu .windowsX86 p 0 62 4 .none,
     cpu .windowsX86 p 0 66 2 (.frame .read 40 8),
     cpu .windowsX86 p 0 68 2 (.frame .read 48 8),
     cpu .windowsX86 p 0 70 2 (.frame .read 56 8),
     cpu .windowsX86 p 0 72 2 (.frame .read 64 8),
     cpu .windowsX86 p 0 74 1 (.frame .read 72 8),
     cpu .windowsX86 p 0 75 1 (.frame .read 80 8),
     cpu .windowsX86 p 0 76 1 .popReturn]

def loopPlan (a : Profile) (p : Key) (i : Nat) : List Word → List Action
  | [] => endPlan p a
  | fd::rest => onePlan p i fd a ++ loopPlan a p (i+1) rest

def plan (a : Profile) (p : Key) (fds : List Word) :=
  headPlan p a ++ loopPlan a p 0 fds

end Quic.ShellClose
