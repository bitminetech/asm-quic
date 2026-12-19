import Proofs.QuicOnLossTimerSentRing
import Proofs.QuicOnLossTimerSelection
import Proofs.QuicOnLossTimerPost

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.SetLossTimer (Space spaceBase)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.CryptoUnacked (address frameOffset packedOffset readWord)

set_option maxHeartbeats 1000000

variable {pr : Profile} {p : Buffers} {q : Space} {m n : Bytes} {r : SentRing}
  {v : Address} {d w : Nat}


open Quic.StreamDropRx (readLE_succ readLE_bound)
open Quic.SetLossTimer (unset)

private theorem equalDigits {a k : Nat} (eq : readLE m a k = readLE n a k) :
    ∀ i < k, m (a+i) = n (a+i) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [readLE_succ,readLE_succ] at eq
    have l := UInt8.toNat_lt (m a)
    have r := UInt8.toNat_lt (n a)
    intro i hi
    cases i with
    | zero => apply UInt8.toNat_inj.mp;rw [Nat.add_zero];omega
    | succ i =>
      rw [show a+i.succ = (a+1)+i by omega]
      exact ih (by omega) i (by omega)

theorem storeCurrent (m : Bytes) (v : Address) : storeWord m v (atWord m v) = m := by
  have eq := wordWritten m v (wordAt m v)
  have h : readLE (storeWord m v (atWord m v)) v.toNat 8 = readLE m v.toNat 8 := by
    have nat := congrArg BitVec.toNat eq
    simp only [wordAt,BitVec.toNat_ofNat] at nat
    rw [Nat.mod_eq_of_lt (readLE_bound _ _ 8),Nat.mod_eq_of_lt (readLE_bound _ _ 8)] at nat
    exact nat
  funext i
  by_cases hit : v.toNat ≤ i ∧ i < v.toNat + 8
  · have same := equalDigits h (i-v.toNat) (by omega)
    rwa [Nat.add_sub_of_le hit.1] at same
  · simp only [storeWord,Write.apply,if_neg hit]

def oldCount (p : Buffers) (m : Bytes) := atWord m (backoffAddr p)

theorem rewound_count (g : Geometry pr p) (m : Bytes) (q : Space) (r : SentRing) :
    atWord (rewound p m q r) (backoffAddr p) = oldCount p m := by
  have sm : Quic.Space.offset q.layout ≤ 1336 := by cases q <;> decide
  have addr : (backoffAddr p).toNat = p.connection.toNat + 2296 :=
    g.at_conn (d := 2296) (by decide)
  have away : (spaceBase p.connection q).toNat+8 ≤ (backoffAddr p).toNat := by
    rw [g.space_nat,addr];omega
  have after : (cursor p q).toNat + 8 ≤ (backoffAddr p).toNat := by
    rw [g.cursor_nat,addr];omega
  have flag : atWord (posted p m q) (backoffAddr p) = oldCount p m :=
    wordPreserved _ _ _ _ (.inl away)
  rw [rewound]
  split
  · exact flag
  · exact (wordPreserved _ _ _ _ (.inl after)).trans flag

theorem View.counter (h : View p n (rewound p m q r)) (g : Geometry pr p) :
    Word pr p n (backoffAddr p) (oldCount p m) := by
  rw [← rewound_count g m q r]
  apply h.arena g (i := p.conn+2296)
  · unfold backoffAddr Buffers.connection
    rw [BitVec.ofNat_add,BitVec.add_assoc];rfl
  · have := g.slot;omega
  · have := g.connAlign;omega

theorem probed_same (g : Geometry pr p) (sat : oldCount p m = unset) :
    probed p m q r = rewound p m q r := by
  change storeWord _ _ (increment (oldCount p m)) = _
  rw [increment_eq,if_pos sat,← rewound_count g m q r]
  exact storeCurrent _ _

theorem probed_succ (sat : oldCount p m ≠ unset) :
    probed p m q r = written (rewound p m q r) (backoffAddr p) (oldCount p m + 1) := by
  change storeWord _ _ (increment (oldCount p m)) = _
  rw [increment_eq,if_neg sat]
  rfl

end Quic.OnLossTimer.Registered
