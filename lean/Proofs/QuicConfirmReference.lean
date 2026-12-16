import Proofs.QuicDiscardSpaceHandoff

namespace Quic.Confirm.Registered

open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock)
open Quic.DropSpaceRecords (readWord readBound decode writeWord_outside WordContains readWord_writeWord_outside)
open Quic.DiscardSpace (Same send receive)
open Quic.DiscardSpace.Registered (Loan ValidPayload Handoff Outcome Retained reference_total
  handshake_decode info_bounds validPayload)
variable {m u arg : Bytes} {n c : Nat}

theorem confirm_handoff (a : Client m n c) :
    Handoff a.toLoan.toNode (confirm m c) := by
  constructor
  · intro i hi
    have sep := a.toLoan.toNode.apart hi
    apply writeWord_outside
    change ¬ (c + 72 ≤ i ∧ i < c + 72 + 8)
    change i < c ∨ c + 2520 ≤ i at sep
    omega
  · intro i hi
    change confirm m c (c+i) = m (c+i)
    exact writeWord_outside _ _ _ _ (by unfold WordContains; omega)
  · intro i lo hi
    change c + 80 ≤ i at lo
    exact writeWord_outside _ _ _ _ (by unfold WordContains; omega)
  · intro live i hi
    have lower := (info_bounds a.toLoan live i hi).1
    have room := a.toLoan.toNode.range.2
    change c + 2520 ≤ a.heap.start at room
    change readWord (confirm m c) ((DropSpaceRecords.ring m ⟨c,1⟩).infoOffset i) = readWord m ((DropSpaceRecords.ring m ⟨c,1⟩).infoOffset i)
    apply readWord_writeWord_outside
    right
    omega

/-- The flag update preserves the slot and both CRYPTO allocations. -/
def discardLoan (a : Client m n c) : Loan (confirm m c) n ⟨c,1⟩ :=
  Handoff.loan a.toLoan (confirm_handoff a)

theorem tls_retained (a : Client m n c) (nonzero : readWord m (c + 2032) ≠ 0) :
    Retained (confirm m c) ⟨c,1⟩ (readWord m (c + 2032)) := by
  right
  have fields := a.separate nonzero
  rw [(confirm_handoff a).tx,(confirm_handoff a).rx]
  exact ⟨fields.1,fields.2.1⟩

theorem tls_grant (a : Client m n c) {raw}
    (effect : Outcome (discardLoan a) raw u) :
    ∃ h : Heap u n, ValidPayload h (readWord m (c + 2032)) := by
  obtain ⟨h,_,_,owned⟩ := effect.2
  refine ⟨h,?_⟩
  by_cases zero : readWord m (c + 2032) = 0
  · exact .inl zero
  · right
    apply (owned _).mpr
    exact ⟨tls_retained a zero,(validPayload a.tls).resolve_left zero⟩

private theorem same_self (n : Nat) (m : Bytes) : Same n m m := fun _ _ => rfl

theorem reference_total_client (a : Client m n (readWord arg 0)) :
    ∃ out, Result n m arg out := by
  let c := readWord arg 0
  let raw := handshake c
  have req : decode raw = ⟨c,1⟩ := handshake_decode (readBound arg 0)
  let loan := discardLoan a
  have total : ∃ out, Outcome loan raw out := by
    have general (q) (l : Loan (confirm m c) n q) (eq : q = decode raw) :
        ∃ out, Outcome l raw out := by
      subst q
      exact reference_total l
    exact general _ loan req.symm
  obtain ⟨dropped,effect⟩ := total
  obtain ⟨heap,valid⟩ := tls_grant a effect
  let released := HeapFree.after heap (readWord m (c + 2032))
  let out := DropSpaceRecords.writeWord released (c + 2032) 0
  exact ⟨out,confirm m c,raw,dropped,released,same_self n _,same_self 16 _,effect.1,
    ⟨heap,valid,same_self n _⟩,same_self n _⟩

end Quic.Confirm.Registered
