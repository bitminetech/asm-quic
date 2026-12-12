import Proofs.QuicAssignIDsRISCV64Control

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem clear_only_bits (slot : Nat) (xs : List Flag) :
    linkWord (clear slot xs).head? = linkWord xs.head? := by
  cases xs <;> rfl

theorem readPairConn {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (m : RAMMachine)
    {slot off : Nat} (hs : slot < s.layout.streamCount) (hi : off + 8 ≤ connectionSize)
    (apart : off + 8 ≤ openedOffset ∨ openedOffset + 8 ≤ off) (value : Word) (count : Nat)
    (writable : s.layout.idWord slot ∈ writeAddresses (key l s)) :
    liveWord s (applyPair s m slot value count) (address s.layout.conn off) =
      liveWord s m (address s.layout.conn off) := by
  unfold applyPair
  rw [liveWord_after_other e _ s.layout.openedWord _ _ List.mem_cons_self
    (fun _ i _ j => connWordApart e.wellFormed hi (by decide) apart i j),
    liveWord_after_other e _ (s.layout.idWord slot) _ _ writable
      (fun _ i _ j => connStreamApart e.wellFormed hs hi (by decide) i j)]

theorem readPairStreamOther {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (m : RAMMachine)
    {slot other off : Nat} (hs : slot < s.layout.streamCount) (ho : other < s.layout.streamCount)
    (hi : off + 8 ≤ streamSize)
    (apart : other ≠ slot ∨ off + 8 ≤ idOffset ∨ idOffset + 8 ≤ off) (value : Word) (count : Nat)
    (writable : s.layout.idWord slot ∈ writeAddresses (key l s)) :
    liveWord s (applyPair s m slot value count) (address (s.layout.stream other) off) =
      liveWord s m (address (s.layout.stream other) off) := by
  unfold applyPair
  rw [liveWord_after_other e _ s.layout.openedWord _ _ List.mem_cons_self
    (fun _ i _ j => (connStreamApart e.wellFormed ho (by decide : openedOffset + 8 ≤ connectionSize) hi j i).symm),
    liveWord_after_other e _ (s.layout.idWord slot) _ _ writable
      (fun _ i _ j => streamsApart e.wellFormed ho hs hi (by decide) apart i j)]

theorem readPairID {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (m : RAMMachine)
    {slot : Nat} (hs : slot < s.layout.streamCount) (value : Word) (count : Nat)
    (writable : s.layout.idWord slot ∈ writeAddresses (key l s)) :
    liveWord s (applyPair s m slot value count) (s.layout.idWord slot) = value := by
  unfold applyPair
  rw [liveWord_after_other e _ s.layout.openedWord _ (s.layout.idWord slot) List.mem_cons_self (fun _ i _ j =>
      (connStreamApart e.wellFormed hs (by decide : openedOffset + 8 ≤ connectionSize)
        (by decide : idOffset + 8 ≤ streamSize) j i).symm), liveWord_after_same e _ _ _ writable]

theorem clearImage {l : Load .linuxRV} {s : Guest} (e : Loaded l s) (m : RAMMachine)
    (links : List Flag) {slot : Nat} (hs : slot < s.layout.streamCount)
    (inTable : ∀ row ∈ links, row.1 < s.layout.streamCount)
    {value : Word} (valid : value ≠ noID) (count : Nat) (image : ScanImage s m links)
    (writable : s.layout.idWord slot ∈ writeAddresses (key l s)) :
    ScanImage s (applyPair s m slot value count) (clear slot links) := by
  induction links with
  | nil => trivial
  | cons row rest ih =>
    have hr := inTable row List.mem_cons_self
    rcases image with ⟨rid, rn, restImage⟩
    refine ⟨?_, ?_, ih (fun x member => inTable x (List.mem_cons_of_mem row member)) restImage⟩
    · change (liveWord s (applyPair s m slot value count) (s.layout.idWord row.1) = noID) ↔
        (row.2 && row.1 != slot) = true
      by_cases eq : row.1 = slot
      · rw [eq, readPairID e m hs _ _ writable]
        simp [valid]
      · have same : liveWord s (applyPair s m slot value count) (s.layout.idWord row.1) =
              liveWord s m (s.layout.idWord row.1) :=
            readPairStreamOther e m hs hr (by decide : idOffset + 8 ≤ streamSize) (.inl eq) value count writable
        rw [same, rid]
        simp [eq]
    · change liveWord s (applyPair s m slot value count) (address (s.layout.stream row.1) nextOffset) =
        linkWord (clear slot rest).head?
      rw [readPairStreamOther e m hs hr (by decide : nextOffset + 8 ≤ streamSize)
        (.inr (.inl (by decide))) _ _ writable, rn, clear_only_bits]

def assignedWord (server : Bool) (count : Nat) : Word :=
  BitVec.ofNat 64 (4 * count + if server then 1 else 0)

def assignSlots (s : Guest) : List Nat → Nat → RAMMachine → RAMMachine
  | [], _, m => m
  | slot :: rest, count, m =>
    assignSlots s rest (count+1) (applyPair s m slot (assignedWord s.input.server count) (count+1))

theorem assignSlots_mem {s : Guest} {m t : RAMMachine} (h : m.mem = t.mem)
    (slots : List Nat) (opened : Nat) :
    (assignSlots s slots opened m).mem = (assignSlots s slots opened t).mem := by
  induction slots generalizing m t opened with
  | nil => exact h
  | cons slot rest ih => exact ih (applyPair_mem h _ _ _) _

end Quic.AssignIDs.RISCV64
