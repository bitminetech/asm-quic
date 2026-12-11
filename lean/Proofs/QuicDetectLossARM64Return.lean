import Proofs.QuicDetectLossARM64Invalid
import Proofs.QuicDetectLossARM64Space

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

private abbrev addr := instructionAddress

/-- The no-largest-ACK path writes the selected timer and returns success,
without reading RTT samples, looking up any record, or calling congestion
control. The saved-frame words restore the caller's registers. -/
theorem missing_ack_return (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 20) (aligned : s.spAligned = true)
    (timerWritable : s.mem.canWrite (value s 0#5 + 56) 8 = true)
    (largestReadable : s.mem.canRead (value s 0#5 + 16) 8 = true)
    (codeSeparate : Separated base (4 * words.length) (value s 0#5 + 56) 8)
    (stackSeparate : Separated s.sp 96 (value s 0#5 + 56) 8)
    (frameReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset) 8 = true)
    (absent : s.mem.read64 (value s 0#5 + 16) = unset) :
    let selected := value s 0#5
    ∃ t, Fetched (program base) s
      [.fetch (addr base 20) 4, .fetch (addr base 21) 4,
        .fetch (addr base 22) 4, .write (selected + 56) 8,
        .fetch (addr base 23) 4, .read (selected + 16) 8,
        .fetch (addr base 24) 4, .fetch (addr base 25) 4,
        .fetch (addr base 141) 4, .fetch (addr base 142) 4,
        .fetch (addr base 144) 4, .read (s.sp + 80) 16,
        .fetch (addr base 145) 4, .read (s.sp + 64) 16,
        .fetch (addr base 146) 4, .read (s.sp + 48) 16,
        .fetch (addr base 147) 4, .read (s.sp + 32) 16,
        .fetch (addr base 148) 4, .read (s.sp + 16) 16,
        .fetch (addr base 149) 4, .read s.sp 16, .fetch (addr base 150) 4] t ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.sp = s.sp + 176 ∧
      t.mem = s.mem.write64 (selected + 56) unset ∧ t.status = .Running ∧ value t 0#5 = 0 ∧
      t.mem.read64 (selected + 56) = unset ∧
      value t 29#5 = s.mem.read64 s.sp ∧ value t 30#5 = s.mem.read64 (s.sp + 8) ∧
      (∀ reg : BitVec 5, 19 ≤ reg.toNat → reg.toNat ≤ 28 →
        value t reg = s.mem.read64 (s.sp + BitVec.ofNat 64 (16 + 8 * (reg.toNat - 19)))) := by
  obtain ⟨a, reset, aPC, aMem, aImage, aSP, aLive, _, _, _⟩ :=
    reset_selected_timer base s image running pc timerWritable largestReadable codeSeparate
  rw [if_pos absent] at aPC
  obtain ⟨b, statusRun, bPC, bMem, bSP, bLive, status, _⟩ :=
    success_status base a aImage aLive aPC
  have bImage : HasImage base b.mem := by rw [bMem]; exact aImage
  have bStack : b.sp = s.sp := bSP.trans aSP
  have bAligned : b.spAligned = true := by simpa only [State.spAligned, bStack] using aligned
  have bReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      b.mem.canRead (b.sp + BitVec.ofNat 64 offset) 8 = true := by
    intro offset multiple bound
    rw [bMem, aMem, bStack]
    exact write64_canRead _ _ _ _ _ (frameReadable offset multiple bound)
  obtain ⟨t, epilogue, ret, sp, mem, live, fp, lr, saved, registers⟩ :=
    detector_epilogue base b bImage bLive bPC bAligned bReadable
  rw [bStack] at epilogue ret sp fp lr saved
  have patch : t.mem = s.mem.write64 (value s 0#5 + 56) unset := mem.trans (bMem.trans aMem)
  have status' : value t 0#5 = 0 := (registers 0#5 (by decide)).trans status
  have preserved (offset : Nat) (fit : offset + 8 ≤ 96) :
      b.mem.read64 (s.sp + BitVec.ofNat 64 offset) = s.mem.read64 (s.sp + BitVec.ofNat 64 offset) := by
    have apart : Separated (s.sp + BitVec.ofNat 64 offset) 8 (value s 0#5 + 56) 8 := by
      intro i hi j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stackSeparate _ (by omega) j hj
    rw [bMem, aMem]
    exact (wordStable s.mem _ _ unset apart).2.2
  have fpSame : b.mem.read64 s.sp = s.mem.read64 s.sp := by
    have atZero := preserved 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atZero
  have lrSame : b.mem.read64 (s.sp + 8) = s.mem.read64 (s.sp + 8) := preserved 8 (by decide)
  refine ⟨t, ?_, ret.trans lrSame, sp, patch, live, status', ?_,
    fp.trans fpSame, lr.trans lrSame, ?_⟩
  · exact fetchedAppend base s a t _ _ reset (fetchedAppend base a b t _ _ statusRun epilogue)
  · rw [patch, word_roundtrip]
  · intro reg lo hi
    exact (saved reg lo hi).trans (preserved (16 + 8 * (reg.toNat - 19)) (by omega))

/-- The detector fully resolves a valid request to a selected-space address
through the checked linked leaf. The selected connection and number space
remain in their designated registers. -/
theorem selected_space_entry (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 0) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) (stackBase s) 176)
    (leafImage : Quic.Space.ARM64.HasImage (addr base 17 - 4308) s.mem)
    (leafFrame : Separated (addr base 17 - 4308) 28 (stackBase s) 176)
    (savedWritable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canWrite (stackBase s + BitVec.ofNat 64 offset) 8 = true)
    (writeIndex : s.mem.canWrite (stackBase s + 112) 8 = true)
    (readIndex : s.mem.canRead (stackBase s + 112) 8 = true)
    (writeResult : s.mem.canWrite (stackBase s + 120) 8 = true)
    (readResult : s.mem.canRead (stackBase s + 120) 8 = true)
    (requestConn : s.mem.canRead (value s 1#5) 8 = true)
    (requestSpace : s.mem.canRead (value s 1#5 + 8) 8 = true)
    (connApart : Separated (value s 1#5) 8 (stackBase s) 96)
    (spaceApart : Separated (value s 1#5 + 8) 8 (stackBase s) 96)
    (valid : (s.mem.read64 (value s 1#5 + 8)).toNat < 3)
    (fits : (value s 0#5 + s.mem.read64 (value s 1#5)).toNat +
      (Quic.Space.Registered.result (s.mem.read64 (value s 1#5 + 8))).toNat < 2^64) :
    let conn := value s 0#5 + s.mem.read64 (value s 1#5)
    let space := s.mem.read64 (value s 1#5 + 8)
    let relative := Quic.Space.Registered.result space
    let sp := stackBase s
    ∃ (t : State) (trace : List MachineEvent), Fetched (program base) s trace t ∧
      t.pc = addr base 20 ∧ t.sp = sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem = ((saveRegisters s).write64 (sp + 112) space).write64 (sp + 120) relative ∧
      value t 0#5 = conn + relative ∧ value t 19#5 = conn ∧ value t 20#5 = space ∧
      value t 27#5 = value s 0#5 := by
  let sp := stackBase s
  let conn := value s 0#5 + s.mem.read64 (value s 1#5)
  let space := s.mem.read64 (value s 1#5 + 8)
  let relative := Quic.Space.Registered.result space
  let entry := addr base 17 - 4308
  obtain ⟨a, save, aPC, aSP, aMem, aLive, aAligned, aImage, _, aRegs⟩ :=
    detector_prologue base s image running pc aligned frame savedWritable
  have aReq : value a 1#5 = value s 1#5 := aRegs 1#5 (by decide)
  have aState : value a 0#5 = value s 0#5 := aRegs 0#5 (by decide)
  have reqConn : a.mem.canRead (value a 1#5) 8 = true := by
    rw [aReq, aMem]
    exact saved_registers_readable s _ 8 requestConn
  have reqSpace : a.mem.canRead (value a 1#5 + 8) 8 = true := by
    rw [aReq, aMem]
    exact saved_registers_readable s _ 8 requestSpace
  have keepConn : (saveRegisters s).read64 (value s 1#5) = s.mem.read64 (value s 1#5) :=
    saved_registers_outside s _ connApart
  have keepSpace : (saveRegisters s).read64 (value s 1#5 + 8) = space :=
    saved_registers_outside s _ spaceApart
  obtain ⟨b, request, bPC, bMem, bSP, bLive, bState, bConn, bSpace, _⟩ :=
    request_gate base a aImage aLive aPC reqConn reqSpace
  rw [aState] at bState
  rw [aMem, aReq, keepSpace] at bPC bSpace
  rw [aMem, aReq, aState, keepConn] at bConn
  have validWord : ¬2 < space.toNat := by
    change space.toNat < 3 at valid
    omega
  rw [if_neg validWord] at bPC
  have bMemory : b.mem = saveRegisters s := bMem.trans aMem
  have bStack : b.sp = sp := bSP.trans aSP
  have bImage : HasImage base b.mem := by rw [bMem]; exact aImage
  have bAligned : b.spAligned = true := by simpa only [State.spAligned, bSP] using aAligned
  have bFrame : Separated base (4 * words.length) b.sp 176 := by rw [bStack]; exact frame
  have bLeafFrame : Separated entry 28 b.sp 176 := by rw [bStack]; exact leafFrame
  have bLeaf : Quic.Space.ARM64.HasImage entry b.mem := by
    rw [bMemory]
    intro i
    obtain ⟨align, exec, word⟩ := leafImage i
    let a := entry + BitVec.ofNat 64 (4 * i.val)
    have cells (j : Nat) (hj : j < 4) :
        (saveRegisters s).cells (a + BitVec.ofNat 64 j) = s.mem.cells (a + BitVec.ofNat 64 j) := by
      apply saved_registers_cell
      intro k hk
      unfold a
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have idx : i.val < 7 := i.isLt
      exact leafFrame _ (by omega) k (by omega)
    have ⟨perm, _⟩ := stableAll a 4 cells
    change a.toNat % 4 = 0 ∧ (saveRegisters s).canExec a 4 = true ∧
      (saveRegisters s).read32 a = Quic.Space.ARM64.words[i.val]
    refine ⟨align, ?_, ?_⟩
    · simpa only [Memory.canExec, perm] using exec
    · change s.mem.read32 a = _ at word
      rw [← word]
      simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
        cells 2 (by decide), cells 3 (by decide)]
  have bValid : Quic.Space.Registered.validIndex (value b 20#5) := by rw [bSpace]; exact valid
  have bWrite : ∀ o : Word, s.mem.canWrite (sp + o) 8 = true → b.mem.canWrite (b.sp + o) 8 = true := by
    intro o permitted
    rw [bStack, bMemory, saved_registers_writable]
    exact permitted
  have bRead : ∀ o : Word, s.mem.canRead (sp + o) 8 = true → b.mem.canRead (b.sp + o) 8 = true := by
    intro o permitted
    rw [bStack, bMemory]
    exact saved_registers_readable s _ 8 permitted
  have bFits : (value b 19#5).toNat + (Quic.Space.Registered.result (value b 20#5)).toNat < 2^64 := by
    rw [bConn, bSpace]
    exact fits
  obtain ⟨_, _, t, _, lookup, _, done, mem, stack, live, code, address, regs⟩ :=
    space_lookup_linked base b bImage bLive bPC bAligned bFrame bLeaf bLeafFrame bValid
      (bWrite _ writeIndex) (bWrite _ writeResult) (bRead _ readIndex) (bRead _ readResult) bFits
  rw [bMemory, bStack, bSpace] at mem
  rw [bConn, bSpace] at address
  have addressWord : value t 0#5 = conn + relative := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    exact address
  have run := fetchedAppend base s a t _ _ save (fetchedAppend base a b t _ _ request lookup)
  have preserve (reg : BitVec 5) (h0 : reg ≠ 0#5) (h1 : reg ≠ 1#5) (h2 : reg ≠ 2#5) (h30 : reg ≠ 30#5) :
      value t reg = value b reg := regs reg h0 h1 h2 h30
  exact ⟨t, _, run, done, stack.trans bStack, live, code, mem, addressWord,
    (preserve 19#5 (by decide) (by decide) (by decide) (by decide)).trans bConn,
    (preserve 20#5 (by decide) (by decide) (by decide) (by decide)).trans bSpace,
    (preserve 27#5 (by decide) (by decide) (by decide) (by decide)).trans bState⟩

/-- End-to-end linked ARM64 execution for a valid space with no ACK yet.
The only state-region write is NONE to the chosen space's timer. -/
theorem no_largest_ack_equal (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 0) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) (stackBase s) 176)
    (leafImage : Quic.Space.ARM64.HasImage (addr base 17 - 4308) s.mem)
    (leafFrame : Separated (addr base 17 - 4308) 28 (stackBase s) 176)
    (savedWritable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canWrite (stackBase s + BitVec.ofNat 64 offset) 8 = true)
    (savedReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canRead (stackBase s + BitVec.ofNat 64 offset) 8 = true)
    (writeIndex : s.mem.canWrite (stackBase s + 112) 8 = true)
    (readIndex : s.mem.canRead (stackBase s + 112) 8 = true)
    (writeResult : s.mem.canWrite (stackBase s + 120) 8 = true)
    (readResult : s.mem.canRead (stackBase s + 120) 8 = true)
    (requestConn : s.mem.canRead (value s 1#5) 8 = true)
    (requestSpace : s.mem.canRead (value s 1#5 + 8) 8 = true)
    (connApart : Separated (value s 1#5) 8 (stackBase s) 96)
    (spaceApart : Separated (value s 1#5 + 8) 8 (stackBase s) 96)
    (valid : (s.mem.read64 (value s 1#5 + 8)).toNat < 3)
    (fits : (value s 0#5 + s.mem.read64 (value s 1#5)).toNat +
      (Quic.Space.Registered.result (s.mem.read64 (value s 1#5 + 8))).toNat < 2^64)
    (selected : Word)
    (selectedEq : selected = value s 0#5 + s.mem.read64 (value s 1#5) +
      Quic.Space.Registered.result (s.mem.read64 (value s 1#5 + 8)))
    (timerWritable : s.mem.canWrite (selected + 56) 8 = true)
    (largestReadable : s.mem.canRead (selected + 16) 8 = true)
    (timerCode : Separated base (4 * words.length) (selected + 56) 8)
    (timerStack : Separated (stackBase s) 96 (selected + 56) 8)
    (largestStack : Separated (selected + 16) 8 (stackBase s) 176)
    (absent : s.mem.read64 (selected + 16) = unset) :
    let sp := stackBase s
    let space := s.mem.read64 (value s 1#5 + 8)
    let relative := Quic.Space.Registered.result space
    let m := ((saveRegisters s).write64 (sp + 112) space).write64 (sp + 120) relative
    ∃ (t : State) (trace : List MachineEvent), Fetched (program base) s trace t ∧
      t.pc = value s 30#5 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = m.write64 (selected + 56) unset ∧ t.mem.read64 (selected + 56) = unset ∧
      value t 0#5 = 0 ∧ value t 29#5 = value s 29#5 ∧ value t 30#5 = value s 30#5 ∧
      ∀ reg : BitVec 5, 19 ≤ reg.toNat → reg.toNat ≤ 28 → value t reg = value s reg := by
  let sp := stackBase s
  let space := s.mem.read64 (value s 1#5 + 8)
  let relative := Quic.Space.Registered.result space
  let m := ((saveRegisters s).write64 (sp + 112) space).write64 (sp + 120) relative
  obtain ⟨a, trace, start, aPC, aSP, aLive, aImage, aMem, output, _, _, _⟩ :=
    selected_space_entry base s image running pc aligned frame leafImage leafFrame savedWritable
      writeIndex readIndex writeResult readResult requestConn requestSpace connApart spaceApart valid fits
  have selectedReg : value a 0#5 = selected := output.trans selectedEq.symm
  have memory : a.mem = m := aMem
  have aAligned : a.spAligned = true := by
    change (a.sp &&& 15#64 == 0#64) = true
    rw [aSP]
    change (s.sp &&& 15#64 == 0#64) = true at aligned
    have low := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
    rw [BitVec.toNat_and] at low
    change s.sp.toNat &&& (2^4 - 1) = 0 at low
    rw [Nat.and_two_pow_sub_one_eq_mod] at low
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (stackBase s).toNat &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, stackBase, BitVec.toNat_sub]
    change (2^64 - 176 + s.sp.toNat) % 2^64 % 16 = 0
    omega
  have aWrite : a.mem.canWrite (value a 0#5 + 56) 8 = true := by
    rw [selectedReg, memory]
    unfold m
    rw [write64_canWrite, write64_canWrite, saved_registers_writable]
    exact timerWritable
  have readGrant (address : Word) (granted : s.mem.canRead address 8 = true) :
      a.mem.canRead address 8 = true := by
    rw [memory]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (saved_registers_readable s _ _ granted))
  have aRead : a.mem.canRead (value a 0#5 + 16) 8 = true := by rw [selectedReg]; exact readGrant _ largestReadable
  have aCode : Separated base (4 * words.length) (value a 0#5 + 56) 8 := by rw [selectedReg]; exact timerCode
  have aStack : Separated a.sp 96 (value a 0#5 + 56) 8 := by rw [aSP, selectedReg]; exact timerStack
  have aSaved : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      a.mem.canRead (a.sp + BitVec.ofNat 64 offset) 8 = true := by
    intro offset multiple bound
    rw [aSP]
    exact readGrant _ (savedReadable offset multiple bound)
  have scratch (offset : Nat) (fit : offset + 8 ≤ 176) :
      Separated (selected + 16) 8 (sp + BitVec.ofNat 64 offset) 8 := by
    intro i hi j hj
    rw [BitVec.add_assoc sp, ← BitVec.ofNat_add]
    exact largestStack i hi _ (by omega)
  have noAck : a.mem.read64 (value a 0#5 + 16) = unset := by
    rw [selectedReg, memory]
    have keepSaved : (saveRegisters s).read64 (selected + 16) = s.mem.read64 (selected + 16) :=
      saved_registers_outside s _ (fun i hi j hj => largestStack i hi j (by omega))
    have keepInput := (wordStable (saveRegisters s) (sp + 112) (selected + 16) space
      (scratch 112 (by decide))).2.2
    have keepResult := (wordStable ((saveRegisters s).write64 (sp + 112) space)
      (sp + 120) (selected + 16) relative (scratch 120 (by decide))).2.2
    exact keepResult.trans (keepInput.trans (keepSaved.trans absent))
  obtain ⟨t, finish, ret, stack, mem, active, ok, timer, fp, lr, restored⟩ :=
    missing_ack_return base a aImage aLive aPC aAligned aWrite aRead aCode aStack aSaved noAck
  rw [selectedReg] at mem timer
  rw [aSP] at ret stack fp lr restored
  have saved (offset : Nat) (bound : offset + 8 ≤ 96) :
      a.mem.read64 (sp + BitVec.ofNat 64 offset) =
        (saveRegisters s).read64 (sp + BitVec.ofNat 64 offset) := by
    rw [memory]
    have low := (wordStable (saveRegisters s) (sp + 112) (sp + BitVec.ofNat 64 offset) space
      (frameWordsSeparated sp offset 112 (by omega) (by decide) (Or.inl (by omega)))).2.2
    have high := (wordStable ((saveRegisters s).write64 (sp + 112) space) (sp + 120)
      (sp + BitVec.ofNat 64 offset) relative
      (frameWordsSeparated sp offset 120 (by omega) (by decide) (Or.inl (by omega)))).2.2
    exact high.trans low
  have origFP : a.mem.read64 sp = value s 29#5 := by
    have output := (saved 0 (by decide)).trans (saved_register_word s ⟨0, by decide⟩)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using output
  have origLR : a.mem.read64 (sp + 8) = value s 30#5 :=
    (saved 8 (by decide)).trans (saved_register_word s ⟨1, by decide⟩)
  have restoredStack : t.sp = s.sp := by rw [stack, stackBase, BitVec.sub_add_cancel]
  refine ⟨t, _, fetchedAppend base s a t _ _ start finish, ret.trans origLR, restoredStack,
    active, ?_, timer, ok, fp.trans origFP, lr.trans origLR, ?_⟩
  · rw [mem, memory]
  · intro reg lo hi
    exact (restored reg lo hi).trans
      ((saved (16 + 8 * (reg.toNat - 19)) (by omega)).trans (saved_frame_word s reg lo hi))

end Quic.DetectLoss.ARM64
