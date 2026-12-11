import Expected.QuicStreamFindX86
import Proofs.QuicStreamFindX86Loop
import Proofs.QuicStreamFindContract

namespace Quic.StreamFind.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

private theorem output_byte (m : Mem) (p w : Val) (i : Nat) (hi : i < 8) :
    (m.writeSize .q p w).read (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Mem.writeSize, Mem.writeN, Mem.write, Mem.read, BitVec.add_assoc, ← BitVec.shiftRight_add]

private theorem os_image (os : OS) : image os.profile = image .linuxX86 := by cases os <;> rfl
private theorem os_stack (os : OS) : os.profile.stack = 8 := by cases os <;> rfl
private theorem os_fetch (os : OS) : (fetchImage os.profile).length = 51 := by cases os <;> rfl

private theorem replay (os : OS) (load : Load os.profile) (s : Invocation) (e : Entry os load s) :
    ∃ t, (registered os).completed load s (trace os.profile (publicKey load s)) t ∧
      (registered os).Output load s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  obtain ⟨finished, _, live, status, resumed, stack, registers, machineFrame, memory, execution⟩ :=
    runLeaf_correct load.actualEntry s.count s.slots s.cpu e.pc e.running e.canonicalBack e.canonicalExit
      e.valid e.listHead e.canonicalReturn e.outputStack
  obtain ⟨events, steps, pcs, rs, ws⟩ := execution (by simpa only [os_image] using e.code)
    (fun i j hi hj => e.extents.outputCode i j (by simpa only [os_fetch] using hi) hj)
  let t : Invocation := {s with cpu := finished}
  have pathExact : [0,7,10] ++ loopPCs (entryContext s.cpu).query s.slots ++ [45,48,50] =
      pathPCs os.profile (publicKey load s).query s.slots := by
    rw [loopPCs_reference]
    cases os <;> simp only [pathPCs, entryPCs, returnPCs, perSlotPCs, sentinelPCs,
      OS.profile, publicKey, entryContext, loopContext, List.append_assoc]
  have traceEq : (⟨events.map Prod.fst, reads events, writes events⟩ : Registered.Trace) =
      trace os.profile (publicKey load s) := by
    rw [pcs, pathExact, rs, ws]
    simp only [trace, expectedReads, os_stack, if_true]
    rfl
  have atResume : finished.rip = (publicKey load s).continuation := resumed.trans e.link
  have terminal : Complete load.actualEntry (publicKey load s).continuation s.cpu events finished := by
    refine ⟨steps, atResume, ?_⟩
    intro event member
    have pos := List.mem_map_of_mem (f := Prod.fst) member
    rw [pcs, pathExact] at pos
    obtain ⟨off, offMember, equal⟩ := List.mem_map.mp pos
    rw [← equal]
    exact e.extents.resumeOutside off (path_in_text _ _ _ _ offMember)
  refine ⟨t, ⟨events, terminal, rfl, traceEq.symm⟩, ?_, ?_, congrArg some status⟩
  · change finished.mem = s.cpu.mem.writeSize .q s.cpu.regs.rcx (publicKey load s).word ∧ _
    refine ⟨memory, ?_, ?_⟩
    · intro a outside
      change finished.mem.read a = s.cpu.mem.read a
      rw [memory]
      exact Quic.Rd8.X86_64.writeOutput_frame _ _ _ _ outside
    · intro i hi
      change some (finished.mem.read (s.cpu.regs.rcx + BitVec.ofNat 64 i)) = _
      rw [memory]
      exact congrArg some (output_byte _ _ _ _ hi)
  · exact ⟨atResume, stack, live, registers, machineFrame⟩

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_completed
  · intro load s admitted
    obtain ⟨e⟩ := admitted
    exact replay os load s e
  · intro load s left right x y run1 run2
    obtain ⟨first, firstRun, firstGhost, rfl⟩ := run1
    obtain ⟨second, secondRun, secondGhost, rfl⟩ := run2
    obtain ⟨rfl, states⟩ := Complete.deterministic firstRun secondRun
    exact ⟨rfl, firstGhost.trans ((congrArg (fun cpu => {s with cpu := cpu}) states).trans secondGhost.symm)⟩
  · intro load s admitted
    obtain ⟨e⟩ := admitted
    exact footprint_from_extents _ _ e.extents e.valid.linked e.layout

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.StreamFind.X86_64
