import Proofs.QuicOnStopSendingHeap
import Expected.QuicOnStopSendingOwned

namespace Quic.OnStopSending

open Quic.HeapAlloc Quic.HeapFree
open Quic.PeerStream (Directory Layout openThrough add)
open Quic.StreamResetLocal (Queues)

variable {n i bit k later : Nat} {m m' : Bytes} {l : Layout} {xs : List Nat}

structure Same (h : Heap m n) (d : Heap m' n) : Prop where
  start : d.start = h.start
  top : d.top = h.top
  blocks : d.blocks = h.blocks
  freeList : d.freeList = h.freeList

theorem Same.ident (h : Heap m n) : Same h h := ⟨rfl,rfl,rfl,rfl⟩

theorem Same.allocation {h : Heap m n} {d : Heap m' n} (same : Same h d) (off : Nat) :
    allocatedBlock d off = allocatedBlock h off := by
  unfold allocatedBlock
  rw [same.blocks,same.start]

def Opened (h : Heap m n) (out : PeerStream.Outcome) (tx rx : List Nat) : Prop :=
  ∃ d : Heap out.arena n, Same h d ∧ (out.offset ≠ 0 → Queues d out.offset tx rx)

theorem fresh (h : Heap m n) (d : Directory l h.start m xs) (b : bit < 2)
    (ok : k < 2^60) (pick : StreamNew.selected l m = some (i * StreamAt.stride))
    (valid : i < l.count) :
    Queues (addedHeap h d.bounds valid bit k) (l.base.slot i) [] [] := by
  have after := d.insert b ok pick
  have fit := d.bounds.slot_fit (i := i) valid
  have live : readLE (add l m bit k i) (l.base.slot i + 4) 4 = 1 := by
    cases after.chain with
    | cons _ _ live _ _ => exact live
  refine ⟨⟨⟨i,?_,?_⟩,fit.1,fit.2.1,fit.2.2,live⟩,
    ⟨by simp,emptyHead d.bounds m i bit k 72 (.inl rfl),?_,?_⟩,
    ⟨by simp,emptyHead d.bounds m i bit k 304 (.inr rfl),?_,?_⟩⟩
  · change i < readLE _ 936 8
    rw [after.header.streamCount]
    exact valid
  · change _ = readLE _ StreamAt.metadataOffset 8 + i * StreamAt.stride
    rw [after.header.streamTable]; rfl
  all_goals simp

theorem opened (h : Heap m n) (d : Directory l h.start m xs) (b : bit < 2)
    (bound : k + later < 2^60) : Opened h (openThrough l bit m k later) [] [] := by
  induction later generalizing m k xs with
  | zero =>
    rw [openThrough]
    cases pick : StreamNew.selected l m with
    | none => exact ⟨h,Same.ident h,fun nz => False.elim (nz rfl)⟩
    | some off =>
      obtain ⟨i,rfl,valid,_⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      exact ⟨addedHeap h d.bounds valid bit k,⟨rfl,rfl,rfl,rfl⟩,
        fun _ => fresh h d b (by omega) pick valid⟩
  | succ later ih =>
    rw [openThrough]
    cases pick : StreamNew.selected l m with
    | none => exact ⟨h,Same.ident h,fun nz => False.elim (nz rfl)⟩
    | some off =>
      obtain ⟨i,rfl,valid,_⟩ := StreamNew.first pick
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      obtain ⟨heap,same,q⟩ := ih (k := k+1) (addedHeap h d.bounds valid bit k)
        (d.insert b (by omega) pick) (by omega)
      exact ⟨heap,⟨same.start,same.top,same.blocks,same.freeList⟩,q⟩

end Quic.OnStopSending
