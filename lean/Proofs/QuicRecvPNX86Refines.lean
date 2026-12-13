import Proofs.QuicRecvPNX86Core
import Proofs.QuicRecvPNX86_64Determinism

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1200000

def selectedRanges (g : Guest) : List Range :=
  ((bodyAction g).record (machinePacket g).toNat (machineRanges g)).take capacity

theorem recordedOutcome {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) :
    outcome (model os) g = .recorded (actionSeen (bodyAction g))
      (if actionSeen (bodyAction g) then machineRanges g else selectedRanges g) := by
  change Quic.RecvPN.result (entryBytes g) g.layout.space.base.toNat g.layout.packet.base.toNat = _
  simp only [Quic.RecvPN.result, countOffset]
  rw [actionCount loaded, actionPacket g]
  change receive (machineCount g).toNat (machineRanges g) (machinePacket g).toNat = _
  rw [← rangesLength g, receive_selected (canonicalRanges loaded legal),
    if_neg (by rw [rangesLength]; exact Nat.not_lt.mpr legal), ← agrees loaded legal]
  unfold selectedRanges
  cases bodyAction g <;> simp [actionSeen]

theorem rejectedOutcome {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (invalid : 12 < (machineCount g).toNat) : outcome (model os) g = .invalid := by
  change Quic.RecvPN.result (entryBytes g) g.layout.space.base.toNat g.layout.packet.base.toNat = _
  simp only [Quic.RecvPN.result, countOffset]
  rw [actionCount loaded]
  simp [receive, capacity, invalid]

theorem bodyImage {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) {s : Cpu} {m : Mem} {u : Update}
    {es : List Access} {cs : List Call} (same : FrameOnly g.machine s.mem) (effect : BodyMemory g l u s m es cs)
    (bounded : ActionBound (machineCount g).toNat u) (a : Address)
    (outside : ¬ (⟨frame g.machine,96⟩ : Region).Contains a) :
    memoryBytes m a.toNat = if actionSeen u then entryBytes g a.toNat
      else rangeImage (entryBytes g) g.layout.space.base.toNat
        ((u.record (machinePacket g).toNat (machineRanges g)).take capacity) a.toNat := by
  have cap : (machineRanges g).length ≤ capacity := (rangesLength g).symm ▸ legal
  cases effect with
  | duplicate => exact frameByte same _ (by simpa using outside)
  | lower i s =>
    have idx : i < (machineRanges g).length := (rangesLength g).symm ▸ bounded
    change _ = rangeImage _ _ ((modifyRanges _ i _ false).take capacity) _
    rw [List.take_of_length_le (by simpa [modifyRanges] using cap)]
    simpa only [Bool.false_eq_true, if_false, addr, BitVec.add_zero] using
      directCore loaded same idx legal false (machinePacket g) a outside
  | raise i s =>
    have idx : i < (machineRanges g).length := (rangesLength g).symm ▸ bounded
    change _ = rangeImage _ _ ((modifyRanges _ i _ true).take capacity) _
    rw [List.take_of_length_le (by simpa [modifyRanges] using cap)]
    exact directCore loaded same idx legal true (machinePacket g) a outside
  | insert i s pre orig space packet cursor stack _ =>
    exact insertCore loaded (orig.symm ▸ same) stack space packet cursor bounded legal a outside
  | bridge i s stack _ =>
    have next : i+1 < (machineRanges g).length := (rangesLength g).symm ▸ bounded
    change _ = rangeImage _ _ (((Update.bridge i).record _ _).take capacity) _
    rw [List.take_of_length_le]
    · exact bridgeCore loaded same stack next legal a outside
    · rw [bridgeRanges_eq _ _ _ next]
      simp [List.length_eraseIdx, modifyRanges, next]
      omega

theorem resultRefines {os : OS} {l : Load os.profile} {g t : Guest} (loaded : Loaded os l g)
    {es : List Access} {cs : List Call} (memory : ResultMemory l g es cs t.machine) : Refines (model os) g t := by
  intro a out
  have outside : ¬ (⟨frame g.machine,96⟩ : Region).Contains a := by cases os <;> exact out
  change t.machine.mem.read a = _
  rw [← UInt8.toBitVec_ofBitVec (t.machine.mem.read a), ← memoryByteAt]
  apply congrArg UInt8.toBitVec
  cases memory with
  | rejected invalid _ mem =>
    rw [rejectedOutcome loaded invalid, mem]
    exact frameByte (localPointersFrame loaded) _ (by simpa using outside)
  | recorded legal same effect _ mem =>
    have fit : g.layout.seen.base.toNat + 8 ≤ 2^64 :=
      Nat.le_trans (Nat.add_le_add_left loaded.geom.extent.2.2 _)
        (loaded.geom.valid g.layout.seen (by simp))
    rw [recordedOutcome loaded legal, mem, writeMemoryBytes _ _ _ fit _ a.isLt]
    rw [bodyImage loaded legal same effect (actionBound g) a outside]
    cases dup : actionSeen (bodyAction g)
    · simp only [Bool.false_eq_true, if_false, rangeImageSpec]
      rfl
    · simp only [if_true, memoryAfter]
      rfl

theorem executionRefines (os : OS) :
    Across (model os) (fun _ s _ _ t => Refines (model os) s t) := by
  intro l s es cs t loaded run
  obtain ⟨actualEvents, actualCalls, _, ran, _, mem, _, _⟩ := executeReceiver loaded
  exact resultRefines loaded ((deterministic run.2.2 ran).2.2.symm ▸ mem)


theorem executionStatus {os : OS} {l : Load os.profile} {g t : Guest} {es cs}
    (loaded : Loaded os l g) (run : (model os).run l g es cs t) :
    (model os).status t = if (view (model os) g).count ≤ capacity then 0 else 2 := by
  obtain ⟨actualEvents, actualCalls, _, ran, _, mem, _, _⟩ := executeReceiver loaded
  have result : ResultMemory l g actualEvents actualCalls t.machine := (deterministic run.2.2 ran).2.2.symm ▸ mem
  change t.machine.regs.rax =
    if readWord (entryBytes g) (g.layout.space.base.toNat + 72) ≤ capacity then 0 else 2
  rw [actionCount loaded]
  cases result with
  | rejected invalid status _ => rw [if_neg (by unfold capacity; omega)]; exact status
  | recorded legal _ _ status _ => rw [if_pos (show _ ≤ capacity from legal)]; exact status

theorem referenceStatus {os : OS} {l : Load os.profile} {g t : Guest} {es cs}
    (loaded : Loaded os l g) (run : (model os).run l g es cs t) :
    (model os).status t = (status (outcome (model os) g)).toBitVec := by
  rw [executionStatus loaded run]
  change (if readWord (entryBytes g) (g.layout.space.base.toNat + 72) ≤ capacity then 0 else 2) = _
  rw [actionCount loaded]
  by_cases legal : (machineCount g).toNat ≤ 12
  · rw [recordedOutcome loaded legal, if_pos (show _ ≤ capacity from legal)]
    rfl
  · rw [rejectedOutcome loaded (by omega), if_neg (show ¬ _ ≤ capacity from legal)]
    rfl

theorem executionRollback {os : OS} {l : Load os.profile} {g t : Guest} {es cs}
    (loaded : Loaded os l g) (run : (model os).run l g es cs t) : Rollback (model os) g t := by
  intro failed a out
  have refineByte := executionRefines os l g es cs t loaded run a out
  have invalid : 12 < (machineCount g).toNat := by
    apply Nat.lt_of_not_ge
    intro legal
    apply failed
    rw [executionStatus loaded run]
    change (if readWord (entryBytes g) (g.layout.space.base.toNat + 72) ≤ capacity then 0 else 2) = _
    rw [actionCount loaded, if_pos (show _ ≤ capacity from legal)]
  rw [rejectedOutcome loaded invalid] at refineByte
  exact refineByte.trans (by simp [memoryAfter, bytes, model])

theorem executionExists (os : OS) (l : Load os.profile) (g : Guest) (loaded : Loaded os l g) :
    ∃ es cs t, (model os).run l g es cs t := by
  obtain ⟨es, cs, t, run, _, _, _, _⟩ := executeReceiver loaded
  exact ⟨es, cs, ⟨t, g.layout, g.outside⟩, rfl, rfl, run⟩


theorem terminationAndBounds (os : OS) : Terminates (model os) := by
  refine ⟨executionExists os, ?_⟩
  intro l s es cs t loaded run
  obtain ⟨_, _, _, actual, _, _, esLen, csLen⟩ := executeReceiver loaded
  obtain ⟨accesses, calls, _⟩ := deterministic run.2.2 actual
  exact ⟨accesses.symm ▸ esLen, calls.symm ▸ csLen⟩

end Quic.RecvPN.X86_64
