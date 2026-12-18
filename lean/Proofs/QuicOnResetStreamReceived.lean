import Proofs.QuicOnStopSendingFresh
import Proofs.QuicOnResetStreamLimitPost
import Expected.QuicOnResetStreamOwned

namespace Quic.OnResetStream

open Quic.HeapAlloc Quic.HeapFree
open Quic.PeerStream (Layout Directory add decoded countWrite add_eq openThrough)
open Quic.StreamDrop (write_other)
open Quic.StreamDropRx (readLE_agree)
open Quic.StreamNew (readFrame root_before)
open Quic.OnStopSending (Same addedHeap fresh)

variable {l : Layout} {m : Bytes} {i n k bit later : Nat} {xs : List Nat}

theorem addTotal (b : StreamFree.Bounds l.base n) (ok : i < l.count)
    (bit k : Nat) (m : Bytes) (a w : Nat) (sep : a + w ≤ l.base.conn + 2160) :
    readLE (add l m bit k i) a w = readLE m a w := by
  have slot := b.slot_fit (i := i) ok
  have root := root_before b i
  have conn : fixedBytes ≤ l.base.conn := by
    simp only [fixedBytes,StreamFree.Layout.conn,ConnAt.slotOffset,ConnAt.tableOffset]; omega
  have r : l.base.root = l.base.conn + 2184 := rfl
  let buf := (StreamNew.fields l m (PeerStream.child l bit k) i).foldl
    (fun b w => w.apply b) (StreamNew.reserve l m i)
  have apart : WriteApart (countWrite l (k+1)) a w := by
    simp only [WriteApart,countWrite]; omega
  refine (write_other buf _ a w apart).trans ?_
  unfold buf
  refine (read_unchanged _ _ _ _ ?_).trans ?_
  · intro write hw
    have := StreamNew.field_zone hw
    unfold WriteApart
    omega
  · apply readLE_agree
    intro j hj
    unfold StreamNew.reserve StreamAt.stride
    exact if_neg (by omega)

theorem emptyDelivered (b : StreamFree.Bounds l.base n) (m : Bytes) (i bit k : Nat)
    (d : Nat) (which : d = 312 ∨ d = 320) :
    readLE (add l m bit k i) (l.base.slot i + d) 8 = 0 := by
  have root := root_before b i
  have r : l.base.root = l.base.conn + 2184 := rfl
  let buf := (StreamNew.fields l m (PeerStream.child l bit k) i).foldl
    (fun b w => w.apply b) (StreamNew.reserve l m i)
  have apart : WriteApart (countWrite l (k+1)) (l.base.slot i + d) 8 := by
    simp only [WriteApart,countWrite]; omega
  refine (write_other buf _ _ _ apart).trans ?_
  unfold buf
  refine (read_unchanged _ _ _ _ ?_).trans ?_
  · intro write hw
    simp only [StreamNew.fields,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [WriteApart] <;> omega
  · refine Eq.trans ?_ PeerStream.zeroTag
    · apply readLE_agree
      intro j hj
      unfold StreamNew.reserve StreamAt.stride
      rw [if_pos (by omega)]
      rw [show l.base.slot i + d + j - l.base.slot i = d + j by omega]
      simp [AllocSlot.liveHeader,Vector.getD,EthLib.Base.ByteOrder.toLE,show ¬ d + j < 4 by omega,
        show d + j ≠ 4 by omega]

def Received (conn : Nat) (h : Heap m n) (out : PeerStream.Outcome) (rx : List Nat) : Prop :=
  ∃ d : Heap out.arena n, Same h d ∧ (out.offset ≠ 0 →
    StreamDropRx.StreamSlot d out.offset ∧ StreamDropRx.Chain d out.offset rx ∧
      Registered.accounted out.arena conn out.offset)

set_option maxHeartbeats 1800000 in
theorem received (h : Heap m n) (d : Directory l h.start m xs) (b : bit < 2)
    (bound : k + later < 2^60)
    (total : readLE m (l.base.conn+2144) 8 ≤ readLE m (l.base.conn+2136) 8) :
    Received l.base.conn h (openThrough l bit m k later) [] := by
  induction later generalizing m k xs with
  | zero =>
    rw [openThrough]
    cases pick : StreamNew.selected l m with
    | none => exact ⟨h,Same.ident h,fun nz => False.elim (nz rfl)⟩
    | some off =>
      obtain ⟨i,rfl,valid,_⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      refine ⟨addedHeap h d.bounds valid bit k,⟨rfl,rfl,rfl,rfl⟩,
        fun _ => ?_⟩
      have q := fresh h d b (by omega) pick valid
      refine ⟨q.slot,q.pending,?_⟩
      change Registered.accounted (add l m bit k i) l.base.conn (l.base.slot i)
      unfold Registered.accounted
      rw [emptyDelivered d.bounds m i bit k 312 (.inl rfl),
        emptyDelivered d.bounds m i bit k 320 (.inr rfl),
        addTotal d.bounds valid bit k m (l.base.conn+2144) 8 (by omega),
        addTotal d.bounds valid bit k m (l.base.conn+2136) 8 (by omega)]
      simpa using total
  | succ later ih =>
    rw [openThrough]
    cases pick : StreamNew.selected l m with
    | none => exact ⟨h,Same.ident h,fun nz => False.elim (nz rfl)⟩
    | some off =>
      obtain ⟨i,rfl,valid,_⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      obtain ⟨heap,same,q⟩ := ih (k := k+1) (addedHeap h d.bounds valid bit k)
        (d.insert b (by omega) pick) (by omega) (by
          rw [addTotal d.bounds valid bit k m (l.base.conn+2144) 8 (by omega),
            addTotal d.bounds valid bit k m (l.base.conn+2136) 8 (by omega)]
          exact total)
      exact ⟨heap,⟨same.start,same.top,same.blocks,same.freeList⟩,q⟩

end Quic.OnResetStream
