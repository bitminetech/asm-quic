import Expected.QuicCopyARM64

namespace Quic.Copy.ARM64
open Arm64

theorem decodeImage : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

theorem fetchImage : FetchExpected := by
  intro base memory loaded i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decodeImage
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 56 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let pc :=  base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : pc + BitVec.ofNat 64 j ≠ pointer := by
    unfold pc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 14 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (pc + BitVec.ofNat 64 j) =
        m.cells (pc + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells pc = m.cells pc := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change pc.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec pc 4 = true ∧
    (m.write8 pointer byte).read32 pc = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 pc = m.read32 pc := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte store preserves every instruction word when its
destination is separated from all 56 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 56 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded


private abbrev Word := BitVec 64

def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

theorem subCarry (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)




private theorem stepAt (base : Address) (s t u : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val)
    (exec : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (events : List Event) (event : Event)
    (obs : observation (instructions[i.val]'(by exact i.isLt)) s = event)
    (tail : Executes base events t u) : Executes base (event :: events) s u := by
  rw [← obs]
  have fetched := fetchImage base s.mem loaded i
  rw [← pc] at fetched
  apply Executes.next running fetched
  rwa [exec]

private theorem pcAdvance (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site address
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem wordChunk (base : Address) (s : State)
    (pc : s.pc = site base 1) (img : HasImage base s.mem) (live : s.status = .Running)
    (enough : 8 ≤ (getCount s).toNat)
    (read : s.mem.canRead (getSrc s) 8 = true) (write : s.mem.canWrite (getDst s) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 56 → address (getDst s) i ≠ address base j) :
    Executes base (coreTrace base (getDst s) (getSrc s) 0 8) s (chunkAfter base s true) := by
  let a := (s.setPState (comparison s)).setPC (site base 2)
  let b := a.setPC (site base 3)
  let c := ((b.writeReg64 .x1 (address (getSrc s) 8)).writeReg64 .x3 (chunkValue s true)).setPC (site base 4)
  let d := ((c.setMem (chunkMemory s true)).writeReg64 .x0 (address (getDst s) 8)).setPC (site base 5)
  let e := (d.writeReg64 .x2 (getCount s - 8)).setPC (site base 6)
  have cmp : (program base).evalInst instructions[1] s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, comparison, getCount, a, evalAddSub, State.readReg,
      State.advancePC, State.setPC, State.setPState, State.writeReg, State.writeReg64, pc, pcAdvance]
  have flags : (comparison s).c = true := by
    simpa [comparison, compareFlags, enough] using compareCarry (getCount s) 8
  have skip : (program base).evalInst instructions[2] a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, flags,
      a, b, State.setPState, State.advancePC, State.setPC, pcAdvance]
  have readReg : s.mem.canRead (s.regs.read 1#5) 8 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 0#5) 8 = true := write
  have load : (program base).evalInst instructions[3] b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, getSrc, readReg, address, chunkValue,
      a, b, c, State.readReg64, State.writeReg64, State.writeReg, State.setPState, State.advancePC, State.setPC, pcAdvance]
  have store : (program base).evalInst instructions[4] c = d := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.writeSized, getDst, writeReg, address, chunkMemory, chunkValue,
      a, b, c, d, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have subEight (x : Word) : (AddWithCarry64 x 18446744073709551607#64 true).1 = x - 8#64 := subCarry x 8
  have decrease : (program base).evalInst instructions[5] d = e := by
    simp [instructions, Program.evalInst, execInstWithSvc, getCount, subEight, evalAddSub, State.readReg,
      a, b, c, d, e, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write]
  have jump : site base 6 + (-20#64) = site base 1 := by
    change base + 24#64 + (-20#64) = base + 4#64
    bv_omega
  have back : (program base).evalInst instructions[6] e = chunkAfter base s true := by
    change e.setPC (site base 6 + (-20#64)) = _
    rw [jump]
    rfl
  have imgAfter : HasImage base d.mem := by
    apply preserveImage64 img _ (s.mem.read64 (getSrc s))
    exact apart
  simp only [coreTrace]
  change Executes base
    [(site base 1, none, none), (site base 2, none, none), (site base 3, some (address (getSrc s) 0, 8), none),
     (site base 4, none, some (address (getDst s) 0, 8)), (site base 5, none, none), (site base 6, none, none)]
    s (chunkAfter base s true)
  apply stepAt base s a _ ⟨1, by decide⟩ img live pc cmp _ _ (by simp [observation, instructions, pc])
  apply stepAt base a b _ ⟨2, by decide⟩ img live rfl skip _ _ rfl
  apply stepAt base b c _ ⟨3, by decide⟩ img live rfl load _ _ (by simp [observation, instructions, evalAddrMode, a, b, State.setPC, State.setPState, State.readReg64, getSrc, address])
  apply stepAt base c d _ ⟨4, by decide⟩ img live rfl store _ _ ?_
  · apply stepAt base d e _ ⟨5, by decide⟩ imgAfter live rfl decrease _ _ rfl
    apply stepAt base e _ _ ⟨6, by decide⟩ imgAfter live rfl back _ _ rfl
    exact .stop _
  · simp [observation, instructions, evalAddrMode, a, b, c, getDst, address,
      State.setPC, State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]


theorem wordIteration : WordChunkExpected := wordChunk

private theorem byteChunk (base : Address) (s : State)
    (pc : s.pc = site base 7) (img : HasImage base s.mem) (live : s.status = .Running)
    (enough : 1 ≤ (getCount s).toNat)
    (read : s.mem.canRead (getSrc s) 1 = true) (write : s.mem.canWrite (getDst s) 1 = true)
    (apart : ∀ i, i < 1 → ∀ j, j < 56 → address (getDst s) i ≠ address base j) :
    Executes base (coreTrace base (getDst s) (getSrc s) 0 1) s (chunkAfter base s false) := by
  let b := s.setPC (site base 8)
  let c := ((b.writeReg64 .x1 (address (getSrc s) 1)).writeReg64 .x3 (chunkValue s false)).setPC (site base 9)
  let d := ((c.setMem (chunkMemory s false)).writeReg64 .x0 (address (getDst s) 1)).setPC (site base 10)
  let e := (d.writeReg64 .x2 (getCount s - 1)).setPC (site base 11)
  have nonzero : getCount s ≠ 0 := by
    intro h
    simp [h] at enough
  change s.readReg64 .x2 ≠ 0 at nonzero
  have skip : (program base).evalInst instructions[7] s = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, nonzero,
      State.readReg, State.advancePC, State.setPC, pc, pcAdvance, b]
    intro h
    exact (nonzero h).elim
  have readReg : s.mem.canRead (s.regs.read 1#5) 1 = true := read
  have writeReg : s.mem.canWrite (s.regs.regs 0#5) 1 = true := write
  have load : (program base).evalInst instructions[8] b = c := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, getSrc, readReg, address, chunkValue,
      b, c, State.readReg64, State.writeReg64, State.writeReg, State.setPState, State.advancePC, State.setPC, pcAdvance]
  have store : (program base).evalInst instructions[9] c = d := by
    simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.writeSized, getDst, writeReg, address, chunkMemory, chunkValue,
      b, c, d, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have subOne (x : Word) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1#64 := subCarry x 1
  have decrease : (program base).evalInst instructions[10] d = e := by
    simp [instructions, Program.evalInst, execInstWithSvc, getCount, subOne, evalAddSub, State.readReg,
      b, c, d, e, State.setPState, State.advancePC, State.setPC, State.setMem, pcAdvance,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write]
  have jump : site base 11 + (-16#64) = site base 7 := by
    change base + 44#64 + (-16#64) = base + 28#64
    bv_omega
  have back : (program base).evalInst instructions[11] e = chunkAfter base s false := by
    change e.setPC (site base 11 + (-16#64)) = _
    rw [jump]
    rfl
  have imgAfter : HasImage base d.mem := by
    apply preserveImage img
    simpa [address] using apart 0 (by decide)
  change Executes base
    [(site base 7, none, none), (site base 8, some (address (getSrc s) 0, 1), none),
     (site base 9, none, some (address (getDst s) 0, 1)), (site base 10, none, none), (site base 11, none, none)]
    s (chunkAfter base s false)
  apply stepAt base s b _ ⟨7, by decide⟩ img live pc skip _ _ (by simp [observation, instructions, pc])
  apply stepAt base b c _ ⟨8, by decide⟩ img live rfl load _ _ (by simp [observation, instructions, evalAddrMode, b, State.setPC, State.readReg64, getSrc, address])
  apply stepAt base c d _ ⟨9, by decide⟩ img live rfl store _ _ ?_
  · apply stepAt base d e _ ⟨10, by decide⟩ imgAfter live rfl decrease _ _ rfl
    apply stepAt base e _ _ ⟨11, by decide⟩ imgAfter live rfl back _ _ rfl
    exact .stop _
  · simp [observation, instructions, evalAddrMode, b, c, getDst, address,
      State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem iteration : ChunkExpected := by
  intro base s eight
  cases eight
  · exact byteChunk base s
  · exact wordChunk base s

theorem entry : EntryExpected := by
  intro base s pc live img readable
  have pc' : s.pc = site base 0 := by simpa [site, address] using pc
  have readReg : s.mem.canRead (s.regs.read 2#5) 8 = true := readable
  apply stepAt base s ((s.writeReg64 .x2 (s.mem.read64 (getCount s))).setPC (site base 1)) _ ⟨0, by decide⟩ img live pc'
  · simp [instructions, Program.evalInst, execInstWithSvc, evalAddrMode, Memory.readSized,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, readReg, getCount, pc', pcAdvance]
  · simp [observation, instructions, evalAddrMode, getCount, pc]
  · exact .stop _

theorem tailEntry : TailEntryExpected := by
  intro base s pc live img small
  let a := (s.setPState (comparison s)).setPC (site base 2)
  have cmp : (program base).evalInst instructions[1] s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, comparison, getCount, a,
      evalAddSub, State.readReg, State.advancePC, State.setPC, State.setPState,
      State.writeReg, State.writeReg64, pc, pcAdvance]
  have flags : (comparison s).c = false := by
    have notEnough : ¬ 8 ≤ (getCount s).toNat := by omega
    simpa [comparison, compareFlags, notEnough] using compareCarry (getCount s) 8
  have jump : site base 2 + 20#64 = site base 7 := by
    change base + 8#64 + 20#64 = base + 28#64
    bv_omega
  have branch : (program base).evalInst instructions[2] a =
      (s.setPState (comparison s)).setPC (site base 7) := by
    simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, flags,
      a, State.setPC, State.setPState, jump]
  apply stepAt base s a _ ⟨1, by decide⟩ img live pc cmp _ _ (by simp [observation, instructions, pc])
  apply stepAt base a _ _ ⟨2, by decide⟩ img live rfl branch _ _ rfl
  exact .stop _

theorem returnFromTail : ReturnExpected := by
  intro base s pc live img zero
  let a := s.setPC (site base 12)
  let b := (a.writeReg64 .x0 0).setPC (site base 13)
  have z : s.readReg .W64 .x2 = 0 := zero
  have jump : site base 7 + 20#64 = site base 12 := by
    change base + 28#64 + 20#64 = base + 48#64
    bv_omega
  have branch : (program base).evalInst instructions[7] s = a := by
    simp [instructions, Program.evalInst, execInstWithSvc, a, z, pc, jump]
  have status : (program base).evalInst instructions[12] a = b := by
    simp [instructions, Program.evalInst, execInstWithSvc, a, b, State.writeReg,
      State.writeReg64, State.advancePC, State.setPC, pcAdvance]
  have ret : (program base).evalInst instructions[13] b = (s.writeReg64 .x0 0).setPC (s.readReg64 .lr) := by
    simp [instructions, Program.evalInst, execInstWithSvc, a, b, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  apply stepAt base s a _ ⟨7, by decide⟩ img live pc branch _ _ (by simp [observation, instructions, pc])
  apply stepAt base a b _ ⟨12, by decide⟩ img live rfl status _ _ rfl
  apply stepAt base b _ _ ⟨13, by decide⟩ img live rfl ret _ _ rfl
  exact .stop _

end Quic.Copy.ARM64
