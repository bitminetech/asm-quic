import Proofs.QuicDetectLossARM64Calls
import Proofs.QuicSetLossTimerARM64Space
import Proofs.QuicDetectLossARM64SavedFrame

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

private theorem sameFetch (base other : Word) (s : State) :
    (program base).fetchMem s.mem s.pc =
      (Quic.Space.ARM64.program other).fetchMem s.mem s.pc := by
  rfl

private theorem sameEval (base other : Word) (s : State) (i : Instr) :
    (program base).evalInst i s = (Quic.Space.ARM64.program other).evalInst i s := by
  rfl

/-- Embed a checked space-leaf execution into the detector's executable
memory semantics. The leaf's own trace model remains available at the call
boundary, independently of the caller's event type. -/
theorem space_fetches (base other : Word) (s t : State)
    {leafEvents : List Quic.Space.Registered.TraceEvent}
    (leaf : Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program other) s leafEvents t) :
    ∃ detectorEvents, Fetched (program base) s detectorEvents t := by
  induction leaf with
  | done => exact ⟨[], .done _⟩
  | @next s target i _ running fetch _ ih =>
    obtain ⟨events, step⟩ := ih
    have linked : (program base).fetchMem s.mem s.pc = some i := by rwa [sameFetch base other s]
    have next : Fetched (program base) ((program base).evalInst i s) events target := by
      rw [sameEval base other s i]
      exact step
    exact ⟨observe s i ++ events, .next running linked next⟩

/-- The selected-space lookup composes the exact detector setup and return
instructions with the independently proved space leaf. Its only data
modifications are the two scratch words owned by the private frame. -/
theorem space_lookup_linked (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = instructionAddress base 13) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (leafImage : Quic.Space.ARM64.HasImage (instructionAddress base 17 - 4308) s.mem)
    (leafFrame : Separated (instructionAddress base 17 - 4308) 28 s.sp 176)
    (index : Quic.Space.Registered.validIndex (value s 20#5))
    (writeIndex : s.mem.canWrite (s.sp + 112) 8 = true)
    (writeResult : s.mem.canWrite (s.sp + 120) 8 = true)
    (readIndex : s.mem.canRead (s.sp + 112) 8 = true)
    (readResult : s.mem.canRead (s.sp + 120) 8 = true)
    (addressFits : (value s 19#5).toNat + (Quic.Space.Registered.result (value s 20#5)).toNat < 2^64) :
    let addr := instructionAddress base
    let entry := addr 17 - 4308
    let relative := Quic.Space.Registered.result (value s 20#5)
    ∃ (a b t : State) (events : List MachineEvent),
      Fetched (program base) s
        ([.fetch (addr 13) 4, .fetch (addr 14) 4, .write (s.sp + 112) 8,
          .fetch (addr 15) 4, .fetch (addr 16) 4, .fetch (addr 17) 4] ++ events ++
          [.fetch (addr 18) 4, .read (s.sp + 120) 8, .fetch (addr 19) 4]) t ∧
      Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program entry) a
        [(entry, some (s.sp + 112, 8), none), (entry + 4, none, none),
          (entry + 8, none, none), (entry + 12, none, none),
          (entry + 16, none, some (s.sp + 120, 8)), (entry + 20, none, none),
          (entry + 24, none, none)] b ∧
      t.pc = addr 20 ∧ t.mem = (s.mem.write64 (s.sp + 112) (value s 20#5)).write64 (s.sp + 120) relative ∧
      t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      (value t 0#5).toNat = (value s 19#5).toNat + relative.toNat ∧
      ∀ reg : BitVec 5, reg ≠ 0#5 → reg ≠ 1#5 → reg ≠ 2#5 → reg ≠ 30#5 → value t reg = value s reg := by
  let entry := instructionAddress base 17 - 4308
  let relative := Quic.Space.Registered.result (value s 20#5)
  obtain ⟨a, setup, aPC, aMem, aSP, aLive, aImage, aInput, aOutput, aLR, aRegs⟩ :=
    space_lookup_call base s image running pc aligned writeIndex frame
  have aLeaf : Quic.Space.ARM64.HasImage entry a.mem := by
    rw [aMem]
    intro i
    obtain ⟨align, exec, word⟩ := leafImage i
    let address := entry + BitVec.ofNat 64 (4 * i.val)
    have cells (j : Nat) (hj : j < 4) :
        (s.mem.write64 (s.sp + 112) (value s 20#5)).cells (address + BitVec.ofNat 64 j) =
          s.mem.cells (address + BitVec.ofNat 64 j) := by
      apply stableCell
      intro k hk
      unfold address
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      change entry + BitVec.ofNat 64 (4 * i.val + j) ≠ s.sp + (BitVec.ofNat 64 112 + BitVec.ofNat 64 k)
      rw [← BitVec.ofNat_add]
      have hi : i.val < 7 := i.isLt
      exact leafFrame (4 * i.val + j) (by omega) (112 + k) (by omega)
    have ⟨perm, _⟩ := stableAll address 4 cells
    change address.toNat % 4 = 0 ∧
      (s.mem.write64 (s.sp + 112) (value s 20#5)).canExec address 4 = true ∧
      (s.mem.write64 (s.sp + 112) (value s 20#5)).read32 address = _
    refine ⟨align, ?_, ?_⟩
    · simpa only [Memory.canExec, perm] using exec
    · change s.mem.read32 address = _ at word
      rw [← word]
      simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
        cells 2 (by decide), cells 3 (by decide)]
  have requested : Quic.Space.ARM64.input a = value s 20#5 := by
    change a.mem.read64 (value a 0#5) = _
    rw [aInput, aMem, word_roundtrip]
  have aReady : Quic.SetLossTimer.ARM64.SpaceCoreEntry entry a := by
    refine ⟨aLive, aLeaf, aPC, requested.symm ▸ index, ?_, ?_, ?_⟩
    · change a.mem.canRead (value a 0#5) 8 = true
      rw [aInput, aMem]
      exact write64_canRead _ _ _ _ _ readIndex
    · change a.mem.canWrite (value a 1#5) 8 = true
      rw [aOutput, aMem]
      exact (wordStable s.mem (s.sp + 112) (s.sp + 120) (value s 20#5)
        (frameWordsSeparated s.sp 120 112 (by decide) (by decide) (by decide))).2.1.trans writeResult
    · intro i hi j hj
      change entry + BitVec.ofNat 64 i ≠ value a 1#5 + BitVec.ofNat 64 j
      rw [aOutput, BitVec.add_assoc]
      change entry + BitVec.ofNat 64 i ≠ s.sp + (BitVec.ofNat 64 120 + BitVec.ofNat 64 j)
      rw [← BitVec.ofNat_add]
      exact leafFrame i hi _ (by omega)
  obtain ⟨b, leaf, bMem, bPC, bSP, bLive, _, bRegs, _⟩ :=
    Quic.SetLossTimer.SpaceARM64.core_equal entry a aReady
  obtain ⟨events, fetched⟩ := space_fetches base entry a b leaf
  have bMemory : b.mem = (s.mem.write64 (s.sp + 112) (value s 20#5)).write64 (s.sp + 120) relative := by
    change b.mem = a.mem.write64 (value a 1#5) (Quic.Space.Registered.result (Quic.Space.ARM64.input a)) at bMem
    rw [bMem, aMem, aOutput, requested]
  have bImage : HasImage base b.mem := by
    rw [bMemory]
    have patch : HasImage base (s.mem.write64 (s.sp + 112) (value s 20#5)) := by rw [← aMem]; exact aImage
    exact stableImage base _ _ _ patch (stackWordSeparated base s.sp 120 frame (by decide))
  have bReturn : b.pc = instructionAddress base 18 := bPC.trans aLR
  have bStack : b.sp = s.sp := bSP.trans aSP
  have bAligned : b.spAligned = true := by simpa only [State.spAligned, bStack] using aligned
  have bReadable : b.mem.canRead (b.sp + 120) 8 = true := by
    rw [bMemory, bStack]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ readResult)
  have keep (reg : BitVec 5) (h0 : reg ≠ 0#5) (h1 : reg ≠ 1#5) (h2 : reg ≠ 2#5) (h30 : reg ≠ 30#5) :
      value b reg = value s reg := (bRegs reg h0 h2).trans (aRegs reg h0 h1 h30)
  have fits : (value b 19#5).toNat + (b.mem.read64 (b.sp + 120)).toNat < 2^64 := by
    rw [keep 19#5 (by decide) (by decide) (by decide) (by decide), bMemory, bStack, word_roundtrip]
    exact addressFits
  obtain ⟨t, resumeRun, done, tMem, tStack, live, address, preserve⟩ :=
    space_lookup_resume base b bImage bLive bReturn bAligned bReadable fits
  rw [bStack] at resumeRun
  rw [keep 19#5 (by decide) (by decide) (by decide) (by decide), bMemory, bStack, word_roundtrip] at address
  refine ⟨a, b, t, events, ?_, ?_, done, tMem.trans bMemory, tStack.trans bStack,
    live, tMem.symm ▸ bImage, address, ?_⟩
  · exact fetchedAppend base s b t _ _ (fetchedAppend base s a b _ _ setup fetched) resumeRun
  · change Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program entry) a
      [(entry, some (value a 0#5, 8), none), (entry + 4, none, none),
        (entry + 8, none, none), (entry + 12, none, none),
        (entry + 16, none, some (value a 1#5, 8)), (entry + 20, none, none),
        (entry + 24, none, none)] b at leaf
    rwa [aInput, aOutput] at leaf
  · intro reg h0 h1 h2 h30
    exact (preserve reg h0).trans (keep reg h0 h1 h2 h30)

end Quic.DetectLoss.ARM64
