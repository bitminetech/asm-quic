import Proofs.QuicRecordGoneProtect
import Proofs.QuicStreamDropRxView
import Proofs.QuicHeapFreeReference
import Expected.QuicRefAckedOutcome

namespace Quic.RecordGone.Registered

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock allocatedBlock_spec block_bounds)
set_option maxHeartbeats 2500000

variable {m u : Bytes} {n : Nat}

/-- Two allocator witnesses on the same state describe the same partition.
    If a block began strictly earlier in the other witness, its smaller
    offset would already identify a common block covering this one. -/
theorem same_partition (a b : Heap m n) {x : Block} (member : x ∈ a.blocks) :
    x ∈ b.blocks := by
  have start : a.start = b.start := a.startWord.symm.trans b.startWord
  have cap : blockBytes a.top = blockBytes b.top := a.size.symm.trans b.size
  have pos : 0 < blockBytes x.order := Nat.two_pow_pos _
  have fit := (a.headers _ member).2.2.2.1
  have within : x.offset < blockBytes b.top := by omega
  obtain ⟨y,ym,covers,_⟩ := b.complete x.offset within
  have atX : x.covers x.offset := ⟨Nat.le_refl _,by omega⟩
  by_cases eq : y.offset = x.offset
  · have hx := (a.headers _ member).2.2.2.2
    have hy := (b.headers _ ym).2.2.2.2
    rw [eq,← start] at hy
    have order := hx.1.symm.trans hy.1
    have free : x.free = y.free := by
      have test := hx.2.symm.trans hy.2
      cases h : x.free <;> cases k : y.free <;> simp [h,k] at test ⊢
    have equal : x = y := by
      cases x;cases y;simp only [Block.mk.injEq];exact ⟨eq.symm,order,free⟩
    exact equal.symm ▸ ym
  · have earlier := Nat.lt_of_le_of_ne covers.1 eq
    have shared : y ∈ a.blocks := same_partition b a ym
    obtain ⟨z,_,_,unique⟩ := a.complete x.offset (by omega)
    have same : x = y := (unique _ member atX).trans (unique _ shared covers).symm
    exact False.elim (eq (congrArg Block.offset same.symm))
termination_by x.offset

def Owned (heap : Heap m n) (off : Nat) := ∃ block, allocatedBlock heap off = some block

theorem same_owned (a b : Heap m n) {off : Nat} (held : Owned a off) : Owned b off := by
  obtain ⟨x,hit⟩ := held
  obtain ⟨member,busy,ptr⟩ := allocatedBlock_spec hit
  have ym := same_partition a b member
  cases test : allocatedBlock b off with
  | some y => exact ⟨y,test⟩
  | none =>
    have bad := List.find?_eq_none.mp test x ym
    have start := a.startWord.symm.trans b.startWord
    simp [busy,ptr,start] at bad

/-- A later frame cannot release an earlier frame's payload again.
    Every eligible packet is either entirely ACK or entirely loss. -/
def Released (n : Nat) (m : Bytes) (retired : List Nat) : Prop :=
  retired.Nodup ∧ ∀ heap : Heap m n, ∀ off ∈ retired, ¬ Owned heap off

theorem Released.nil : Released n m [] := ⟨by simp,by simp⟩

theorem Released.move {xs : List Nat} (h : Released n m xs) (view : Same n u m) :
    Released n u xs := by
  refine ⟨h.1,?_⟩
  intro heap off mem held
  let orig := StreamDropRx.viewHeap heap (actual := m) (fun i hi => (view i hi).symm)
  exact h.2 orig off mem held

theorem Released.extend {old freed : List Nat} (h : Released n m old)
    (before : Heap m n) (after : Heap u n)
    (wasHeld : ∀ off ∈ freed, Owned before off) (unique : freed.Nodup)
    (effect : ∀ off, Owned after off ↔ off ∉ freed ∧ Owned before off) :
    Released n u (old ++ freed) := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨h.1,unique,?_⟩
    intro x hx y hy eq
    subst y
    exact h.2 before x hx (wasHeld _ hy)
  intro heap off mem held
  obtain ⟨fresh,owned⟩ := (effect off).mp (same_owned heap after held)
  rcases List.mem_append.mp mem with prior | new
  · exact h.2 before off prior owned
  exact fresh new

theorem ack_progress {orig : Bytes} {p : RefAcked.Registered.Buffers}
    {data : RefAcked.Registered.Input orig p} {f : FrameCall} {old : List Nat}
    (kind : f.acknowledged = true) (ref : (RefAcked.Registered.refOffset orig p).toNat = f.reference)
    (prior : Released p.extent (RefAcked.Registered.stateBytes orig p) old)
    (result : RefAcked.Registered.Outcome data u) :
    ∃ freed, Apply p.extent (RefAcked.Registered.stateBytes orig p) f freed u ∧
      Released p.extent u (old ++ freed) := by
  obtain ⟨freed,final,pre,unique,effect,view,updated,_,_,partition⟩ := result.complete
  have held : ∀ off ∈ freed, Owned data.heap off := by
    intro off hit
    unfold RefAcked.Result at effect
    split at effect
    · simp [effect.1] at hit
    · simp [effect.1] at hit
    next q branch =>
      exact (data.queue q branch).chain.allocated off (pre.subset hit)
  refine ⟨freed,.ack (queue := data.offsets) (final := final) kind data.heap ?_
    pre unique ?_ view,prior.extend data.heap updated held unique partition⟩
  · rw [← ref];exact data.queue
  rw [← ref];exact effect

theorem loss_empty {state input : Bytes} {i : Nat} {old : List Nat}
    (mode : (request input).acknowledged = false)
    (history : Progress n state input i old m) : old = [] := by
  induction history with
  | start => rfl
  | advance prev atIndex step ih =>
    have facts := get_frame _ _ atIndex
    cases step with
    | loss => exact (List.append_nil _).trans ih
    | ack kind => exact False.elim (Bool.noConfusion (kind.symm.trans (facts.2.2.2.trans mode)))

end Quic.RecordGone.Registered