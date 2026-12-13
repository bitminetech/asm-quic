import Proofs.QuicRecvPNARM64Finish
import Proofs.QuicRecvPNARM64Determinism

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem resultCount (os : OS) (s : Guest) :
    (view (model os) s).count = (machineCount s).toNat :=
  (readCountBytes s).symm

theorem resultExistence {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) : ∃ es cs t, (model os).run l s es cs t := by
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨es, cs, actual, ran, _⟩ := legalExecution loaded legal
    exact ⟨_, _, {s with machine := actual}, rfl, rfl, ran⟩
  · obtain ⟨actual, ran, _⟩ := invalidExecution loaded (Nat.lt_of_not_ge legal)
    exact ⟨_, [], {s with machine := actual}, rfl, rfl, ran⟩

theorem executionStatus {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t) :
    (model os).status t = if (view (model os) s).count ≤ capacity then 0 else 2 := by
  rw [resultCount]
  change w t.machine 0 = if (machineCount s).toNat ≤ 12 then 0 else 2
  split
  · rename_i legal
    obtain ⟨_, _, actual, ran, _, status, _⟩ := legalExecution loaded legal
    rw [(deterministic run.2.2 ran).2.2]
    exact status
  · rename_i bad
    obtain ⟨actual, ran, status, _⟩ := invalidExecution loaded (Nat.lt_of_not_ge bad)
    rw [(deterministic run.2.2 ran).2.2]
    exact status

theorem referenceStatus {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t) :
    (model os).status t = (status (outcome (model os) s)).toBitVec := by
  rw [executionStatus loaded run]
  change (if readWord (entryBytes s) (s.layout.space.base.toNat + countOffset) ≤ capacity
    then 0 else 2) = (status (result (entryBytes s) s.layout.space.base.toNat s.layout.packet.base.toNat)).toBitVec
  unfold result receive
  split
  · rename_i legal
    dsimp only
    rw [if_neg (Nat.not_lt.mpr legal)]
    split <;> rfl
  · rename_i bad
    dsimp only
    rw [if_pos (Nat.lt_of_not_ge bad)]
    rfl

theorem frameRead8Outside {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (a : Address) (outside : ¬ (localStack os.profile s.machine.sp).Contains a) :
    (frameSavedMemory s.machine).read8 a = s.machine.mem.read8 a := by
  simp only [Memory.read8]
  rw [frameSavedCellOutside]
  intro j hj equal
  apply outside
  rw [equal]
  have base : s.machine.sp - 112 = (stackRegion os.profile s.machine.sp).base := by
    simp [stackRegion, frameBytes]
  rw [base]
  have fit := fitsAt (loaded.geom.valid (stackRegion os.profile s.machine.sp) (by simp))
    (i := j) (n := 1) (by decide) (by
      change j + 1 ≤ privateStackSize os.profile + os.profile.stack
      rw [frameBytes]
      omega)
  change (stackRegion os.profile s.machine.sp).base.toNat ≤ _ ∧
      (addr (stackRegion os.profile s.machine.sp).base j).toNat <
        (stackRegion os.profile s.machine.sp).base.toNat + privateStackSize os.profile
  refine ⟨fit.1, ?_⟩
  have natAddr : (addr (stackRegion os.profile s.machine.sp).base j).toNat =
      (stackRegion os.profile s.machine.sp).base.toNat + j := by
    have interval := loaded.geom.valid (stackRegion os.profile s.machine.sp) (by simp)
    unfold addr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (stackRegion os.profile s.machine.sp).base.toNat + (privateStackSize os.profile +
      os.profile.stack) ≤ 2^64 at interval
    rw [frameBytes] at interval
    rw [Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [natAddr, frameBytes]
  omega

theorem executionRollback {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t) :
    Rollback (model os) s t := by
  intro nonzero a outside
  have observed := executionStatus loaded run
  rw [resultCount] at observed
  by_cases legal : (machineCount s).toNat ≤ 12
  · exact (nonzero (by simpa [capacity, legal] using observed)).elim
  · obtain ⟨actual, ran, _, _, mem, _⟩ := invalidExecution loaded (Nat.lt_of_not_ge legal)
    change t.machine.mem.read8 a = s.machine.mem.read8 a
    rw [(deterministic run.2.2 ran).2.2, mem]
    exact frameRead8Outside loaded a outside

theorem terminationAndBounds (os : OS) : Terminates (model os) := by
  refine ⟨fun _ _ => resultExistence, ?_⟩
  intro l s es cs t loaded run
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨_, _, _, ran, calls, _, _, _, events, _, _, _⟩ := legalExecution loaded legal
    obtain ⟨trace, nested, _⟩ := deterministic run.2.2 ran
    exact ⟨trace.symm ▸ events, nested.symm ▸ calls⟩
  · obtain ⟨_, ran, _⟩ := invalidExecution loaded (Nat.lt_of_not_ge legal)
    obtain ⟨trace, nested, _⟩ := deterministic run.2.2 ran
    rw [trace, nested]
    have bad : 12 < (machineCount s).toNat := Nat.lt_of_not_ge legal
    simp [entryEvents, bad, prologueEvents, bodyStartEvents, epilogueEvents]

theorem executionCalleePreconditions {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t) :
    ∀ c ∈ cs, CallReady l s.layout s.machine.sp (view (model os) s) c := by
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨_, _, _, ran, _, _, _, _, _, callees, _, _⟩ := legalExecution loaded legal
    have calls := (deterministic run.2.2 ran).2.1
    rw [calls]
    exact callees
  · obtain ⟨_, ran, _⟩ := invalidExecution loaded (Nat.lt_of_not_ge legal)
    rw [(deterministic run.2.2 ran).2.1]
    simp

theorem executionABI (os : OS) : Across (model os) (fun l s _ _ t => (model os).abi l s t) := by
  intro l s es cs t loaded run
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨_, _, _, ran, _, _, _, _, _, _, _, pc, state, preserve, _⟩ := legalExecution loaded legal
    have eq := (deterministic run.2.2 ran).2.2
    exact ⟨eq ▸ pc, eq ▸ state, eq ▸ preserve⟩
  · obtain ⟨_, ran, _, _, _, pc, state, preserve⟩ := invalidExecution loaded (Nat.lt_of_not_ge legal)
    have eq := (deterministic run.2.2 ran).2.2
    exact ⟨eq ▸ pc, eq ▸ state, eq ▸ preserve⟩

end Quic.RecvPN.ARM64
