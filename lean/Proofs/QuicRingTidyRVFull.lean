import Expected.QuicRingTidyRVFull
import Proofs.QuicRingTidyRVPrefix
import Proofs.QuicRingTidyRVScan
import Proofs.QuicRingTidyRVSuffix
import Proofs.QuicRingTidyLinked

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

private theorem patchRegs (s : RAMMachine) (physical value : Address) :
    (patchWord s physical value).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

private theorem patchCongr {a b : RAMMachine} (same : a.mem = b.mem) (physical value : Address) :
    (patchWord a physical value).mem = (patchWord b physical value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, same]

private theorem prefixOther (s : RAMMachine) (pc : Address) (dst q : Register)
    (v : RegisterType dst) (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) (notDst : q ≠ dst) :
    (prefixNext s pc dst v).regs.get? q = s.regs.get? q :=
  (read_put_other _ .PC q _ notPC).trans
    ((read_put_other _ dst q _ notDst).trans (read_put_other _ .nextPC q _ notNext))

private theorem prefixValue (s : RAMMachine) (pc : Address) (dst : Register)
    (v : RegisterType dst) (notPC : dst ≠ .PC) :
    (prefixNext s pc dst v).regs.get? dst = some v :=
  (read_put_other _ .PC dst _ notPC).trans (read_put _ dst _)

private theorem storeOther (s : RAMMachine) (pc phys v : Address) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (suffixStore s pc phys v).regs.get? q = s.regs.get? q := by
  unfold suffixStore
  rw [read_put_other _ .PC q _ notPC, patchRegs]
  exact read_put_other _ .nextPC q _ notNext

private theorem full_with_trace (c : Call) (entry : FullEntry c) :
    ∃ steps afterScan after, c.run.run c.entry = .ok (some steps) after ∧
      steps ≤ 13 * c.count.toNat + 15 ∧
      after.regs.get? .PC = some c.target ∧
      after.regs.get? .x10 = some 0 ∧
      (∀ q, ¬ FullScratch q → after.regs.get? q = c.entry.regs.get? q) ∧
      after.mem = (patchWord (patchWord c.entry c.headPhysical c.finalHead)
        c.countPhysical c.finalCount).mem ∧
      Fetched c.base executePrefix (prefixEvents c) c.entry c.prefix ∧
      Fetched c.base executeScan c.scanEvents c.prefix afterScan ∧
      Fetched c.base executeSuffix (suffixEvents c) afterScan after := by
  have loads := prefix_execution c.mapping c.entry c.base c.metadata entry.cap entry.head entry.count
  have self : ScanFrame c.prefix c.prefix := ⟨fun _ _ => rfl, rfl⟩
  have ip : c.prefix.regs.get? .PC = some (scanPC c.base 6) := by
    unfold Call.prefix PrefixState
    unfold prefixNext scanPC
    simpa only [BitVec.add_assoc] using (read_put _ .PC (c.base + 2 + 2 + 2))
  have ring : c.prefix.regs.get? .x11 = some c.records := by
    unfold Call.prefix PrefixState
    rw [prefixOther _ _ .x14 .x11 _ (by decide) (by decide) (by decide),
      prefixOther _ _ .x13 .x11 _ (by decide) (by decide) (by decide),
      prefixOther _ _ .x12 .x11 _ (by decide) (by decide) (by decide)]
    exact entry.ring
  have cap : c.prefix.regs.get? .x12 = some c.capacity := by
    unfold Call.prefix PrefixState
    rw [prefixOther _ _ .x14 .x12 _ (by decide) (by decide) (by decide),
      prefixOther _ _ .x13 .x12 _ (by decide) (by decide) (by decide)]
    exact prefixValue _ _ .x12 _ (by decide)
  have head : c.prefix.regs.get? .x13 = some c.head := by
    unfold Call.prefix PrefixState
    rw [prefixOther _ _ .x14 .x13 _ (by decide) (by decide) (by decide)]
    exact prefixValue _ _ .x13 _ (by decide)
  have count : c.prefix.regs.get? .x14 = some c.count := prefixValue _ _ .x14 _ (by decide)
  obtain ⟨steps, afterScan, scanning, budget, frame, exitPC, endHead, endCount, observedScan⟩ :=
    scan_trace c.mapping c.prefix c.prefix c.base c.records c.capacity c.head c.count
      entry.scan self ip ring cap head count entry.inside
  obtain ⟨writeHead, writeCount, status, ret⟩ := entry.suffix afterScan frame exitPC endHead endCount
  have returning := suffix_execution c.mapping afterScan c.exit c.metadata c.finalHead c.finalCount
    c.headPhysical c.countPhysical c.target writeHead writeCount status ret
  have enters : threeLoads.run c.entry = .ok true c.prefix := loads
  have exits : storesAndReturn.run afterScan = .ok true (c.finished afterScan) := returning
  refine ⟨steps + 7, afterScan, c.finished afterScan, ?_, by omega, ?_, ?_, ?_, ?_,
    prefix_trace c entry, observedScan, suffix_trace c afterScan writeHead writeCount status ret⟩
  · simp only [Call.run, run_bind, enters, scanning, exits, run_pure, Bool.not_true,
      Bool.false_eq_true, if_false, if_true]
  · exact read_put _ .PC _
  · unfold Call.finished suffixReturn prefixStage
    rw [read_put_other _ .PC .x10 _ (by decide), read_put_other _ .nextPC .x10 _ (by decide),
      read_put_other _ .nextPC .x10 _ (by decide)]
    exact prefixValue _ _ .x10 _ (by decide)
  · intro q preserved
    have scratch : ¬ ScanScratch q := fun h => preserved (.inl h)
    have notPC : q ≠ .PC := fun h => scratch (.inl h)
    have notNext : q ≠ .nextPC := fun h => scratch (.inr (.inl h))
    have notX10 : q ≠ .x10 := fun h => preserved (.inr (.inl h))
    have notX12 : q ≠ .x12 := fun h => preserved (.inr (.inr h))
    have notX13 : q ≠ .x13 := fun h => scratch (.inr (.inr (.inl h)))
    have notX14 : q ≠ .x14 := fun h => scratch (.inr (.inr (.inr (.inl h))))
    unfold Call.finished suffixReturn prefixStage
    rw [read_put_other _ .PC q _ notPC, read_put_other _ .nextPC q _ notNext,
      read_put_other _ .nextPC q _ notNext]
    unfold Call.statusSet suffixStatus Call.countStored Call.headStored
    rw [prefixOther _ _ .x10 q _ notPC notNext notX10, storeOther _ _ _ _ q notPC notNext,
      storeOther _ _ _ _ q notPC notNext, frame.1 q scratch]
    unfold Call.prefix PrefixState
    rw [prefixOther _ _ .x14 q _ notPC notNext notX14, prefixOther _ _ .x13 q _ notPC notNext notX13,
      prefixOther _ _ .x12 q _ notPC notNext notX12]
  · change (patchWord (prefixStage (suffixStore afterScan c.exit c.headPhysical c.finalHead)
        (c.exit + 2)) c.countPhysical c.finalCount).mem = _
    apply patchCongr
    change (patchWord (prefixStage afterScan c.exit) c.headPhysical c.finalHead).mem = _
    apply patchCongr
    exact frame.2

theorem full_execution : FullExecutionExpected := by
  intro c entry
  obtain ⟨steps, _, after, run, bound, ip, status, registers, memory, _⟩ := full_with_trace c entry
  exact ⟨steps, after, run, bound, ip, status, registers, memory⟩

theorem trace_execution : TraceExecutionExpected := by
  intro c entry
  obtain ⟨steps, afterScan, after, run, _, ip, _, _, _, prePath, scanPath, postPath⟩ :=
    full_with_trace c entry
  exact ⟨steps, afterScan, after, run, prePath, scanPath, postPath, ip⟩

private theorem scanEvents_congr (base records : Address) (a b : Nat → Bool)
    (capacity head count : Nat) (inside : head < capacity)
    (equal : ∀ i, i < capacity → a i = b i) :
    scanEvents base records a capacity head count = scanEvents base records b capacity head count := by
  induction count generalizing head with
  | zero => rfl
  | succ count ih =>
    have nextInside : advanceHead capacity head < capacity := by
      unfold advanceHead
      split <;> omega
    simp only [scanEvents, equal head inside, ih _ nextInside]

theorem trace_noninterference : TraceNoninterferenceExpected := by
  intro c d cEntry dEntry eq
  obtain ⟨base, metadata, records, target, capacity, head, count, live⟩ := eq
  obtain ⟨_, leftScan, left, _, leftPrefix, leftLoop, leftSuffix, leftPC⟩ := trace_execution c cEntry
  obtain ⟨_, rightScan, right, _, rightPrefix, rightLoop, rightSuffix, rightPC⟩ := trace_execution d dEntry
  have pre : prefixEvents d = prefixEvents c := by simp only [prefixEvents, base, metadata]
  have post : suffixEvents d = suffixEvents c := by simp only [suffixEvents, base, metadata]
  rw [← records] at live
  have loop : d.scanEvents = c.scanEvents := by
    unfold Call.scanEvents
    rw [← base, ← records, ← capacity, ← head, ← count]
    exact scanEvents_congr c.base c.records (mappedLive d.mapping c.records)
      (mappedLive c.mapping c.records) c.capacity.toNat c.head.toNat c.count.toNat cEntry.inside
      (fun i hi => (live i hi).symm)
  rw [pre] at rightPrefix
  rw [loop] at rightLoop
  rw [post] at rightSuffix
  rw [← target] at rightPC
  exact ⟨prefixEvents c, c.scanEvents, suffixEvents c, leftScan, rightScan, left, right,
    leftPrefix, rightPrefix, leftLoop, rightLoop, leftSuffix, rightSuffix, leftPC, rightPC⟩

theorem linked_full_execution : LinkedFullExecutionExpected := by
  intro load site c linked entry target grants
  have branch := Linked.loaded_target .linuxRV load site c.mapping.byteAt linked
  exact ⟨branch.trans entry.symm, full_execution c grants⟩

end Quic.RingTidy.RISCV64
