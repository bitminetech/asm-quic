import Expected.QuicStreamFindARM64
import Proofs.QuicStreamFindARM64Loop
import Proofs.QuicStreamFindContract

namespace Quic.StreamFind.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

private theorem output_byte (m : Memory) (p w : Address) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl

private theorem no_stack (os : OS) : os.profile.stack ≠ 8 := by cases os <;> decide
private theorem os_fetch (os : OS) : (fetchImage os.profile).length = 64 := by cases os <;> rfl

private theorem replay (os : OS) (load : Load os.profile) (s : Invocation) (e : Entry os load s) :
    ∃ t, (registered os).completed load s (trace os.profile (publicKey load s)) t ∧
      (registered os).Output load s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  obtain ⟨finished, _, live, status, resumed, stack, registers, machineFrame, memory, execution⟩ :=
    runLeaf_correct load.actualEntry s.count s.slots s.cpu e.pc e.running e.tableReadable
      e.headReadable e.queryReadable e.outputWritable e.valid e.listHead e.slotReadable
  obtain ⟨events, steps, pcs, rs, ws⟩ := execution e.code
    (fun i j hi hj => e.extents.outputCode i j (by simpa only [os_fetch] using hi) hj)
  let t : Invocation := {s with cpu := finished}
  have pathExact : [0,4,8,12] ++ loopPCs (entryContext s.cpu).id s.slots ++ [52,56,60] =
      pathPCs os.profile (publicKey load s).query s.slots := by
    rw [loopPCs_reference]
    cases os <;> simp only [pathPCs, entryPCs, returnPCs, perSlotPCs, sentinelPCs,
      OS.profile, publicKey, queryPtr, entryContext, loopContext, List.append_assoc]
  have traceEq : (⟨events.map Prod.fst, reads events, writes events⟩ : Registered.Trace) =
      trace os.profile (publicKey load s) := by
    rw [pcs, pathExact, rs, ws]
    simp only [trace, expectedReads, no_stack, if_false, List.append_nil]
    rfl
  have atResume : finished.pc = (publicKey load s).continuation := resumed.trans e.link
  have terminal : Complete load.actualEntry (publicKey load s).continuation s.cpu events finished := by
    refine ⟨steps, atResume, ?_⟩
    intro event member
    have pos := List.mem_map_of_mem (f := Prod.fst) member
    rw [pcs, pathExact] at pos
    obtain ⟨off, offMember, equal⟩ := List.mem_map.mp pos
    rw [← equal]
    exact e.extents.resumeOutside off (path_in_text _ _ _ _ offMember)
  refine ⟨t, ⟨events, terminal, rfl, traceEq.symm⟩, ?_, ?_, congrArg some status⟩
  · change finished.mem = s.cpu.mem.write64 (outputPtr s.cpu) (publicKey load s).word ∧ _
    refine ⟨memory, ?_, ?_⟩
    · intro a outside
      change finished.mem.read8 a = s.cpu.mem.read8 a
      rw [memory]
      change (s.cpu.mem.write64 (outputPtr s.cpu) (publicKey load s).word).read8 a = s.cpu.mem.read8 a
      simp only [Memory.read8, Quic.Rd8.ARM64.stableCell s.cpu.mem (outputPtr s.cpu) a (publicKey load s).word outside]
    · intro i hi
      change some (finished.mem.read8 (outputPtr s.cpu + BitVec.ofNat 64 i)) = _
      rw [memory]
      exact congrArg some (output_byte _ _ _ _ hi)
  · exact ⟨atResume, stack, live, registers, machineFrame⟩

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_completed
  · intro load s admitted
    exact replay os load s admitted
  · intro load s left right x y run1 run2
    obtain ⟨first, firstRun, firstGhost, rfl⟩ := run1
    obtain ⟨second, secondRun, secondGhost, rfl⟩ := run2
    obtain ⟨rfl, states⟩ := Complete.deterministic firstRun secondRun
    exact ⟨rfl, firstGhost.trans ((congrArg (fun cpu => {s with cpu := cpu}) states).trans secondGhost.symm)⟩
  · intro load s admitted
    exact footprint_from_extents _ _ admitted.extents admitted.valid.linked admitted.layout

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.StreamFind.ARM64
