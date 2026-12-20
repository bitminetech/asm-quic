import Proofs.QuicRangesRemoveARM64Baseline
import Proofs.QuicStreamOutARM64DeleteGrant

namespace Quic.RangesRemove.ARM64

open Arm64 Quic.RangesRemove.Registered
open Quic.Put24.Contract (Load)

private theorem schedulerStepDet {base : Word} {s t u : State}
    (step : Step (program base) s t) (other : Step (program base) s u) : t = u := by
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

theorem schedulerTraceDet {base : BitVec 64} {events : List Event} {s t u : State}
    (run : Traced base events s t) (other : Traced base events s u) : t = u := by
  induction run generalizing u with
  | nil => cases other; rfl
  | next _ _ step _ ih =>
    cases other with
    | next _ _ step' rest =>
      cases schedulerStepDet step step'
      exact ih rest

end Quic.RangesRemove.ARM64

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


open Quic.RangesRemove.ARM64 (event entryTrace preloadTrace callTrace loopTrace exitTrace)

def deleteLog (p : Profile) (b : Buffers) (count : Nat) : RemoveLog :=
  let base := b.child .remove
  let list := listBase b
  let arg := cell p b 0
  ([event base 0 (.some (.readByte list)),event base 1 (.some (.readPair arg)),event base 2] ++
    [event base 3,event base 4,event base 5,event base 6]) ++
    loopTrace base list 0 (count-1) ++ exitTrace base list

theorem AtDelete.trace (h : AtDelete a m s) (e : Loaded l a) {q : Quic.StreamOut.State}
    (data : LossImage a.b (wordAt m) q.losses) (pos : 0 < q.losses.count)
    (fit : q.losses.count ≤ 4) :
    callTrace (a.b.child .remove) s = deleteLog os.profile a.b q.losses.count := by
  have cap : (RangesRemove.ARM64.capacity s).toNat = 4 := by rw [(h.args e).2];rfl
  have idx : (RangesRemove.ARM64.index s).toNat = 0 := by rw [(h.args e).1];rfl
  have cnt := h.count (q := q) e data
  have list : s.readReg64 (.gpr 0) = listBase a.b := h.list
  have arg : s.readReg64 (.gpr 1) = cell os.profile a.b 0 := h.arg
  simp only [callTrace,entryTrace,cap,idx,cnt,if_pos (And.intro fit pos),if_neg (Nat.not_lt.mpr fit),
    if_neg (Nat.not_le.mpr pos),Nat.sub_zero,preloadTrace,list,arg]
  rfl

theorem deleteLog_bound (p : Profile) (b : Buffers) {count : Nat}
    (pos : 0 < count) (fit : count ≤ 4) : (deleteLog p b count).length ≤ 50 := by
  have cases : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl

end Quic.StreamOut.ARM64
