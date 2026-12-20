import Proofs.QuicRangesRemoveX86Baseline
import Proofs.QuicStreamOutX86DeleteGrant

namespace Quic.RangesRemove.X86_64

open X86 Quic.RangesRemove.Registered
open Quic.Put24.Contract (Load)

theorem schedulerTraceDet {base : BitVec 64} {events : List Event} {s t u : Cpu}
    (run : Traced base events s t) (other : Traced base events s u) : t = u := by
  induction run generalizing u with
  | nil => cases other; rfl
  | next _ _ _ _ loaded _ ih =>
    cases other with
    | next _ _ _ _ loaded' rest =>
      cases Option.some.inj (loaded.symm.trans loaded')
      exact ih rest

end Quic.RangesRemove.X86_64

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {n : Nat}

open Quic.StreamFree.Registered (wordAt)


open Quic.RangesRemove.X86_64 (event entryTrace preloadTrace callTrace loopTrace exitTrace)

def deleteLog (p : Profile) (b : Buffers) (count : Nat) : RemoveLog :=
  let base := b.child .remove
  let list := listBase b
  let arg := cell p b 32
  ([event base 0 (.some (.readByte list)),event base 3 (.some (.read arg)),
    event base 6 (.some (.read (arg+8)))] ++
    (RangesRemove.X86_64.safeTrace base ++ [event base 15,event base 17])) ++
    loopTrace base list 0 (count-1) ++ exitTrace base list (childSP p b)

theorem AtDelete.trace (h : AtDelete a m s) (e : Loaded l a) {q : Quic.StreamOut.State}
    (data : LossImage a.b (wordAt m) q.losses) (pos : 0 < q.losses.count)
    (fit : q.losses.count ≤ 4) :
    callTrace (a.b.child .remove) s = deleteLog os.profile a.b q.losses.count := by
  have cap : (RangesRemove.X86_64.capacity s).toNat = 4 := by rw [(h.args e).2];rfl
  have idx : (RangesRemove.X86_64.index s).toNat = 0 := by rw [(h.args e).1];rfl
  have cnt := h.count (q := q) e data
  simp only [callTrace,entryTrace,cap,idx,cnt,if_pos (And.intro fit pos),if_neg (Nat.not_lt.mpr fit),
    if_neg (Nat.not_le.mpr pos),Nat.sub_zero,preloadTrace,h.list,h.arg,h.sp]
  rfl

theorem deleteLog_bound (p : Profile) (b : Buffers) {count : Nat}
    (pos : 0 < count) (fit : count ≤ 4) : (deleteLog p b count).length ≤ 50 := by
  have cases : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl

end Quic.StreamOut.X86_64
