import Expected.QuicFrameAckContract

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

inductive Call where
  | header
  | choose
  | first
  | extra
  | ecn
  | recover

namespace Call

def index (j : Call) (p : Profile) : Site p :=
  ⟨match j with
    | .header => 0
    | .choose => 1
    | .first => 2
    | .extra => 3
    | .ecn => 4
    | .recover => 5, by cases p <;> cases j <;> decide⟩

def offset (j : Call) (p : Profile) : Nat :=
  let select := fun x a r => match p with
    | .linuxX86 | .windowsX86 | .macosX86 => x
    | .linuxRV => r
    | _ => a
  match j with
  | .header => select 94 80 76
  | .choose => select 138 116 100
  | .first => select 295 256 214
  | .extra => select 476 404 326
  | .ecn => select 648 532 426
  | .recover => select 713 580 468

def next (j : Call) (p : Profile) := j.offset p + p.callLength

variable {p : Profile}

end Call

end Quic.FrameAck.Registered
