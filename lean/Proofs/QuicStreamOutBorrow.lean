import Expected.QuicStreamOutData
import Proofs.QuicStreamReadReference

namespace Quic.StreamOut.Registered
open Quic.StreamRead

/-- On a live queue the writer borrows only reachable headers and authorized
    payload. The scheduler can change unrelated bytes of the same arena. -/
structure Borrow (k : Public) (old now : Word) (header payload : Nat → Prop) : Prop where
  loans : Provenance k old header payload
  fixed : ∀ link, header link → headerFits k.values.arenaExtent link →
    metadata now k.arena link = metadata old k.arena link

variable {k : Public} {old now : Word} {header payload : Nat → Prop}
    {x y : Nat → UInt8} {link remaining : Nat}

theorem Borrow.reaches (h : Borrow k old now header payload)
    (fits : destinationFits k.values) (pos : 0 < k.values.count) (valid : queueFits k.values k.queue)
    (reach : Reaches k (metadata now k.arena) link remaining) :
    Reaches k (metadata old k.arena) link remaining := by
  induction reach with
  | head => exact .head
  | next _ hdr chunk ih =>
    have eq := h.fixed _ (h.loans.metadataPublic fits pos valid _ _ ih hdr) hdr
    rw [eq] at chunk ⊢
    exact .next ih hdr chunk

theorem Borrow.provenance (h : Borrow k old now header payload) :
    Provenance k now header payload := by
  constructor
  · intro fits pos valid link remaining reach hdr
    exact h.loans.metadataPublic fits pos valid _ _ (h.reaches fits pos valid reach) hdr
  · intro fits pos valid link remaining reach hdr chunk
    have prev := h.reaches fits pos valid reach
    have eq := h.fixed _ (h.loans.metadataPublic fits pos valid _ _ prev hdr) hdr
    rw [eq] at chunk ⊢
    exact h.loans.payloadAuthorized fits pos valid _ _ prev hdr chunk

theorem Borrow.partition (h : Borrow k old now header payload)
    (same : ∀ i, payload i → i < k.values.arenaExtent → y i = x i)
    (fits : destinationFits k.values) (pos : 0 < k.values.count) (valid : queueFits k.values k.queue)
    (reach : Reaches k (metadata old k.arena) link remaining) :
    slices k.values.arenaExtent (metadata now k.arena) link remaining =
      slices k.values.arenaExtent (metadata old k.arena) link remaining ∧
    ∀ parts, slices k.values.arenaExtent (metadata old k.arena) link remaining = some parts →
      contents parts y = contents parts x := by
  induction remaining using Nat.strongRecOn generalizing link with
  | ind budget ih =>
    rw [slices,slices.eq_1 k.values.arenaExtent (metadata old k.arena) link budget]
    by_cases last : link = 0
    · by_cases empty : budget = 0 <;> simp [last,empty,contents]
    by_cases hdr : headerFits k.values.arenaExtent link
    · have eq := h.fixed _ (h.loans.metadataPublic fits pos valid _ _ reach hdr) hdr
      simp only [last,if_false,if_pos hdr,eq]
      by_cases chunk : chunkFits k.values.arenaExtent link budget (metadata old k.arena link)
      · have smaller : budget - (metadata old k.arena link).length < budget := by
          have := chunk.1
          have := chunk.2.1
          omega
        obtain ⟨rest,bytes⟩ := ih _ smaller (.next reach hdr chunk)
        simp only [dif_pos chunk,rest,true_and]
        intro parts out
        cases tail : slices k.values.arenaExtent (metadata old k.arena)
            (metadata old k.arena link).next (budget - (metadata old k.arena link).length) with
        | none => simp [tail] at out
        | some xs =>
          simp only [tail,Option.map_some,Option.some.injEq] at out
          rw [← out]
          have next := bytes _ tail
          unfold contents at next ⊢
          simp only [List.flatMap_cons,next]
          congr 1
          apply List.map_congr_left
          intro i hi
          have lt := List.mem_range.mp hi
          have loan := h.loans.payloadAuthorized fits pos valid _ _ reach hdr chunk i lt
          apply same _ loan
          have := chunk.2.2
          unfold chunkHeaderSize at *
          omega
      · simp [chunk]
    · simp [last,hdr]

theorem Borrow.read (h : Borrow k old now header payload)
    (same : ∀ i, payload i → i < k.values.arenaExtent → y i = x i) :
    StreamRead.reference k.values k.queue (metadata now k.arena) y =
      StreamRead.reference k.values k.queue (metadata old k.arena) x := by
  unfold StreamRead.reference
  split
  · rfl
  next enough =>
    split
    · rfl
    next positive =>
      split
      · rfl
      next valid =>
        obtain ⟨eq,data⟩ := h.partition same (by unfold destinationFits;omega)
          (by omega) (by unfold queueFits;omega) .head
        rw [eq]
        cases parts : slices k.values.arenaExtent (metadata old k.arena) k.queue.head
            (k.queue.written-k.queue.base) with
        | none => rfl
        | some xs =>
          have read := data _ parts
          unfold contents at read
          simp only [read]

end Quic.StreamOut.Registered
