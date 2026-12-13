import Proofs.QuicRecvPNRISCV64ScopeReceiver
import Proofs.QuicRecvPNRISCV64Refines

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

private theorem slotsLimit (g : Guest) (legal : (machineCount g).toNat ≤ 12) (u : Update) :
    writeSlots g u ≤ 12 := by
  cases u <;> first | exact legal | exact Nat.min_le_right _ _

theorem executionSafety : Safe model := by
  intro l g es cs t loaded ran
  have run := modelRun loaded ran
  refine ⟨loaded.borrow, ?_, run.2.2.2.2.2.isolated⟩
  rw [run.1]
  change ∀ e ∈ receiverEvents l g, Permitted l g.layout g.stack (view model g).count e
  rw [← show (machineCount g).toNat = (view model g).count from initialCount loaded]
  have size : (if legalCount g then writeSlots g (bodyAction g) else 0) ≤ 12 := by
    split
    · rename_i legal
      exact slotsLimit g (of_decide_eq_true legal) _
    · omega
  intro e member
  obtain ⟨fetch, rd, wr⟩ := receiverScope loaded e member
  refine ⟨fetch, ?_, ?_⟩
  · exact rd
  · cases h : e.write with
    | none => trivial
    | some pair =>
      obtain ⟨p, n⟩ := pair
      rw [h] at wr
      rcases wr with stack | ⟨_,seen⟩ | ⟨_,count | ranges⟩
      · exact Or.inl stack
      · exact Or.inr (Or.inl seen)
      · exact Or.inr (Or.inr (Or.inl count))
      · exact Or.inr (Or.inr (Or.inr ⟨ranges.1,Nat.le_trans ranges.2 (by simp only [rangeRegion]; change _ + 16 * _ ≤ _ + 16 * 12; omega)⟩))

theorem executionFetch :
    Across model (fun l _ es _ _ => ∀ e ∈ es, ∃ r ∈ codeRegions l, Fits r e.fetch e.fetchWidth ∧ r.Contains e.pc) := by
  intro l g es cs t loaded ran e mem
  rw [(modelRun loaded ran).1] at mem
  exact (receiverScope loaded e mem).1

theorem executionStatus {l : Load .linuxRV} {g t : Guest} {es cs}
    (loaded : Loaded l g) (ran : model.run l g es cs t) :
    model.status t = if (machineCount g).toNat ≤ 12 then 0 else 2 := by
  change (t.machine.regs.get? .x10).getD 0 = _
  have h := (modelRun loaded ran).2.2.2.2.2.result
  change t.machine.regs.get? .x10 = some (if legalCount g then 0 else 2) at h
  rw [h]
  simp [legalCount]

theorem referenceStatus {l : Load .linuxRV} {g t : Guest} {es cs}
    (loaded : Loaded l g) (ran : model.run l g es cs t) :
    model.status t = (status (outcome model g)).toBitVec := by
  rw [executionStatus loaded ran]
  split
  · rename_i legal
    rw [recordedOutcome loaded legal]
    rfl
  · rename_i bad
    rw [rejectedOutcome loaded (by omega)]
    rfl

theorem executionRollback :
    Across model (fun _ g _ _ t => Rollback model g t) := by
  intro l g es cs t loaded ran fail a outside
  have bad : 12 < (machineCount g).toNat := by
    by_cases good : (machineCount g).toNat ≤ 12
    · exact False.elim (fail ((executionStatus loaded ran).trans (if_pos good)))
    · omega
  have refineOut := executionRefines l g es cs t loaded ran a outside
  change model.byte t a = (memoryAfter (entryBytes g) g.layout.space.base.toNat
    g.layout.seen.base.toNat (outcome model g) a.toNat).toBitVec at refineOut
  rw [rejectedOutcome loaded bad] at refineOut
  change model.byte t a = (entryBytes g a.toNat).toBitVec at refineOut
  simpa only [entryBytes,BitVec.ofNat_toNat,UInt8.toBitVec_ofBitVec] using refineOut

theorem executionTiming : PublicTiming model := by
  intro l l' g g' es es' cs cs' t t' loaded loaded' ran ran' eq charge cost
  rw [executionConfidential l l' g g' es es' cs cs' t t' loaded loaded' ran ran' eq]

end Quic.RecvPN.RISCV64
