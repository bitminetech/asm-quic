import Proofs.QuicConnFreeRetire

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.HeapFree
open Quic.StreamFree (heapAfterEdit)
open Quic.StreamDropRx (heapAfterRelease write_other)

def Safe (start : Nat) (es : List Effect) : Prop :=
  ∀ a, Effect.clear a ∈ es → fixedBytes ≤ a ∧ a + 8 ≤ start

def Unwritten (es : List Effect) (a w : Nat) : Prop :=
  ∀ q, Effect.clear q ∈ es → q + 8 ≤ a ∨ a + w ≤ q

inductive Execute (n : Nat) :
    {m : Bytes} → Heap m n → List Effect → {u : Bytes} → Heap u n → Prop where
  | nil {m : Bytes} {h : Heap m n} : Execute n h [] h
  | skip {m u : Bytes} {h : Heap m n} {k : Heap u n} {tail}
      (rest : Execute n h tail k) : Execute n h (.release 0 :: tail) k
  | release {m u : Bytes} {h : Heap m n} {k : Heap u n} {tail p b}
      (pick : allocatedBlock h p = some b)
      (rest : Execute n (heapAfterRelease h pick) tail k) :
      Execute n h (.release p :: tail) k
  | clear {m u : Bytes} {h : Heap m n} {k : Heap u n} {tail a}
      (fit : fixedBytes ≤ a ∧ a + 8 ≤ h.start)
      (rest : Execute n (heapAfterEdit h (wrt := zero a) fit) tail k) :
      Execute n h (.clear a :: tail) k

variable {es : List Effect}

theorem execute (h : Heap m n) (safe : Safe h.start es)
    (ok : (es.flatMap Effect.blocks).Nodup)
    (live : ∀ off ∈ es.flatMap Effect.blocks, ∃ b, allocatedBlock h off = some b) :
    ∃ u, ∃ k : Heap u n, Execute n h es k := by
  induction es generalizing m with
  | nil => exact ⟨m, h, .nil⟩
  | cons e rest ih =>
    have tail : Safe h.start rest := fun q hit => safe q (List.mem_cons_of_mem _ hit)
    cases e with
    | clear a =>
      have fit := safe a List.mem_cons_self
      obtain ⟨u, k, exec⟩ := ih (heapAfterEdit h (wrt := zero a) fit) tail ok live
      exact ⟨u, k, .clear fit exec⟩
    | release off =>
      by_cases z : off = 0
      · subst off
        obtain ⟨u, k, exec⟩ := ih h tail ok live
        exact ⟨u, k, .skip exec⟩
      · simp only [List.flatMap_cons, Effect.blocks, if_neg z, List.singleton_append] at ok live
        obtain ⟨b, pick⟩ := live off List.mem_cons_self
        obtain ⟨absent, distinct⟩ := List.nodup_cons.mp ok
        have pending : ∀ q ∈ rest.flatMap Effect.blocks,
            ∃ c, allocatedBlock (heapAfterRelease h pick) q = some c := by
          intro q hit
          exact ((Transfer.release h pick).allocation q).mpr
            ⟨by simp; intro eq; subst q; exact absent hit, live q (List.mem_cons_of_mem _ hit)⟩
        obtain ⟨u, k, exec⟩ := ih (heapAfterRelease h pick) tail distinct pending
        exact ⟨u, k, .release pick exec⟩

theorem Execute.result (r : Execute n h es k) :
    Apply n m es u ∧ Transfer h k (es.flatMap Effect.blocks) := by
  induction r with
  | nil => exact ⟨.nil _, .refl _⟩
  | @skip m _ h _ _ _ ih =>
    have same : after h 0 = m := by simp [after, writes]
    exact ⟨.release h (.inl rfl) (by rw [same]; exact ih.1), ih.2⟩
  | @release _ _ h _ _ p b pick _ ih =>
    have pos := allocatedBlock_pos pick
    refine ⟨.release h (.inr ⟨b, pick⟩) ih.1, ?_⟩
    rw [List.flatMap_cons, Effect.blocks, if_neg (by omega)]
    exact (Transfer.release h pick).trans ih.2
  | @clear _ _ h _ tail a fit _ ih =>
    exact ⟨.clear ih.1, (Transfer.edit h (w := zero a) fit).trans ih.2⟩

theorem Execute.read (r : Execute n h es k) {a w : Nat}
    (ok : a + w ≤ heapUsedField ∨ fixedBytes ≤ a ∧ a + w ≤ h.start)
    (away : Unwritten es a w) : readLE u a w = readLE m a w := by
  induction r with
  | nil => rfl
  | skip _ ih => exact ih ok (fun q hit => away q (List.mem_cons_of_mem _ hit))
  | release pick _ ih =>
    exact (ih ok (fun q hit => away q (List.mem_cons_of_mem _ hit))).trans (release_read _ pick ok)
  | clear fit _ ih =>
    exact (ih ok (fun q hit => away q (List.mem_cons_of_mem _ hit))).trans
      (write_other _ (zero _) _ _ (away _ List.mem_cons_self))

end Quic.ConnFree
