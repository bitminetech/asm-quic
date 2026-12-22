import Expected.QuicOnAckContract

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

inductive Call where
  | choose
  | lookup
  | retire
  | sample
  | detect
  | rescan
  | grow
  | tidy
  | evidence
  | timer

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .choose => 0
    | .lookup => 1
    | .retire => 2
    | .sample => 3
    | .detect => 4
    | .rescan => 5
    | .grow => 6
    | .tidy => 7
    | .evidence => 8
    | .timer => 9, by cases p <;> cases j <;> decide⟩

def offset (j : Call) (p : Profile) : Nat :=
  let select := fun x a r => match p with
    | .linuxX86 | .windowsX86 | .macosX86 => x
    | .linuxRV => r
    | _ => a
  match j with
  | .choose => select 92 88 76
  | .lookup => select 359 356 296
  | .retire => select 549 528 450
  | .sample => select 646 612 514
  | .detect => select 690 636 538
  | .rescan => select 736 676 566
  | .grow => select 814 740 632
  | .tidy => select 838 760 652
  | .evidence => select 880 796 684
  | .timer => select 922 832 716

def next (j : Call) (p : Profile) := j.offset p + p.callLength

variable {p : Profile}

end Call

end Quic.OnAck.Registered
