import Expected.QuicCopyARM64
import Proofs.QuicCopyReference
import Std.Tactic.BVDecide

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

private theorem followedBy (a : Executes base first s t) (b : Executes base rest t u) :
    Executes base (first ++ rest) s u := by
  induction a with
  | stop => exact b
  | next live fetch tail ih => exact .next live fetch (ih b)

private theorem addressShift (p : Address) (a b : Nat) :
    address (address p a) b = address p (a + b) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem unchangedPerm (m : Memory) (p : Address) (f : BitVec 8) (q : Address) :
    (m.write8 p f).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    cases h : m.cells p with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, h]
    | some v =>
      obtain ⟨perm, byte⟩ := v
      cases perm <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.write8, Memory.perm, h]

private theorem chunkPermission (s : State) (eight : Bool) (p : Address) :
    (chunkMemory s eight).perm p = s.mem.perm p := by
  cases eight <;> simp [chunkMemory, Memory.write64, unchangedPerm]

private theorem chunkAllPerm (s : State) (eight : Bool) (p : Address)
    (test : Option Perm → Bool) (n : Nat) :
    (chunkMemory s eight).allPerm test p n = s.mem.allPerm test p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, chunkPermission, ih]

private theorem writeNoLazy (m : Memory) (p : Address) (f : BitVec 8) (q : Address)
    (n : Nat) (safe : m.allNoLazyFree q n = true) : (m.write8 p f).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at safe ⊢
    refine ⟨?_, ih _ safe.2⟩
    by_cases h : q = p
    · subst q
      cases hp : m.rawPerm p <;> simp [Memory.write8, Memory.isLazyFree, hp]
    · simpa [Memory.write8, Memory.isLazyFree, h] using safe.1

private theorem chunkNoLazy (s : State) (eight : Bool) (p : Address)
    (n : Nat) (safe : s.mem.allNoLazyFree p n = true) :
    (chunkMemory s eight).allNoLazyFree p n = true := by
  cases eight
  · exact writeNoLazy _ _ _ _ _ safe
  · simp only [chunkMemory, if_true, Memory.write64]
    repeat apply writeNoLazy
    exact safe

private theorem chunkReads (base : Address) (s : State) (eight : Bool) :
    getSrc (chunkAfter base s eight) = address (getSrc s) (chunkWidth eight) := by
  cases eight <;> simp [getSrc, chunkAfter, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, State.setMem, State.setPState, State.setPC]

private theorem chunkWrites (base : Address) (s : State) (eight : Bool) :
    getDst (chunkAfter base s eight) = address (getDst s) (chunkWidth eight) := by
  cases eight <;> simp [getDst, chunkAfter, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, State.setMem, State.setPState, State.setPC]

private theorem chunkLink (base : Address) (s : State) (eight : Bool) :
    (chunkAfter base s eight).readReg64 .lr = s.readReg64 .lr := by
  cases eight <;> simp [chunkAfter, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, State.setMem, State.setPState, State.setPC]

private theorem chunkRemaining (base : Address) (s : State) (eight : Bool)
    (fits : chunkWidth eight ≤ (getCount s).toNat) :
    (getCount (chunkAfter base s eight)).toNat = (getCount s).toNat - chunkWidth eight := by
  have plus : ∀ x : Nat, x < 2^64 → ∀ y, y ≤ x →
      (2^64 - y + x) % 2^64 = x - y := by
    intro x size y small
    rw [show 2^64 - y + x = x - y + 2^64 by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  cases eight <;>
    simp [getCount, chunkAfter, chunkWidth, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, State.setMem, State.setPState, State.setPC, BitVec.toNat_sub] at *
  all_goals exact plus _ (BitVec.isLt _) _ fits

private theorem chunkReady (base : Address) (s : State) (eight : Bool)
    (ready : LoopReady base s) (fits : chunkWidth eight ≤ (getCount s).toNat) :
    LoopReady base (chunkAfter base s eight) := by
  obtain ⟨live, img, perms, separate⟩ := ready
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases eight <;> exact live
  · cases eight
    · apply preserveImage img
      simpa [address] using separate 0 (by simp [chunkWidth] at fits; omega)
    · apply preserveImage64 img
      intro i hi
      exact separate i (by simp [chunkWidth] at fits; omega)
  · intro i width bound
    rw [chunkRemaining _ _ _ fits] at bound
    have pair := perms (chunkWidth eight + i) width (by omega)
    rw [chunkReads, chunkWrites, addressShift, addressShift]
    change (chunkMemory s eight).canRead _ _ = true ∧ (chunkMemory s eight).canWrite _ _ = true
    simp only [Memory.canRead, Memory.canWrite, Bool.and_eq_true] at pair
    simp only [Memory.canRead, Memory.canWrite, Bool.and_eq_true, chunkAllPerm]
    exact ⟨⟨pair.1.1, chunkNoLazy s eight _ width pair.1.2⟩, pair.2⟩
  · intro i bound
    rw [chunkRemaining _ _ _ fits] at bound
    rw [chunkWrites, addressShift]
    exact separate _ (by omega)

private theorem takeChunk (base : Address) (s : State) (eight : Bool)
    (ready : LoopReady base s) (pc : s.pc = site base (chunkHead eight))
    (fits : chunkWidth eight ≤ (getCount s).toNat) :
    Executes base (coreTrace base (getDst s) (getSrc s) 0 (chunkWidth eight)) s (chunkAfter base s eight) := by
  obtain ⟨live, img, perms, separate⟩ := ready
  have pair := perms 0 (chunkWidth eight) (by omega)
  simp [address] at pair
  exact iteration base s eight pc img live fits pair.1 pair.2
    (fun i hi => separate i (by omega))

private theorem loopWith (base : Address) (invariant final : State → Prop)
    (step : ∀ s eight, invariant s → chunkWidth eight ≤ (getCount s).toNat →
      invariant (chunkAfter base s eight))
    (tail : ∀ s, invariant s → invariant ((s.setPState (comparison s)).setPC (site base 7)))
    (finish : ∀ s, invariant s → getCount s = 0 →
      final ((s.writeReg64 .x0 0).setPC (s.readReg64 .lr))) :
    ∀ s eight, LoopReady base s → s.pc = site base (chunkHead eight) → invariant s →
      ∃ events out, Executes base events s out ∧
        events.length ≤ 5 * (getCount s).toNat + (if eight then 5 else 3) ∧
        out.status = .Running ∧ out.pc = s.readReg64 .lr ∧ getDst out = 0 ∧ final out ∧
        events = loopTrace base (getDst s) (getSrc s) (getCount s).toNat eight := by
  intro s eight ready pc good
  let measure (s : State) (eight : Bool) := 2 * (getCount s).toNat + if eight then 1 else 0
  generalize hmeasure : measure s eight = m
  induction m using Nat.strongRecOn generalizing s eight with
  | ind m ih =>
    let n := (getCount s).toNat
    have hn : (getCount s).toNat = n := rfl
    by_cases fits : chunkWidth eight ≤ n
    · have enough : chunkWidth eight ≤ (getCount s).toNat := by omega
      have count := chunkRemaining base s eight enough
      let next := chunkAfter base s eight
      have count' : (getCount next).toNat = n - chunkWidth eight := by simpa [next, hn] using count
      have smaller : n - chunkWidth eight < n := by cases eight <;> simp [chunkWidth] at fits ⊢ <;> omega
      have nextPC : next.pc = site base (chunkHead eight) := by cases eight <;> rfl
      have smallerMeasure : measure next eight < m := by
        rw [← hmeasure]
        dsimp only [measure]
        rw [count', hn]
        omega
      obtain ⟨rest, out, exec, bound, live, ret, status, keeps, trace⟩ :=
        ih _ smallerMeasure next eight (chunkReady base s eight ready enough) nextPC (step s eight good enough) rfl
      refine ⟨_, out, followedBy (takeChunk base s eight ready pc enough) exec, ?_, live, ?_, status, keeps, ?_⟩
      · rw [List.length_append]
        cases eight <;> simp [chunkWidth, coreTrace, count', hn] at fits bound ⊢ <;> omega
      · exact ret.trans (chunkLink base s eight)
      · rw [loopTrace, if_pos enough, trace, chunkReads, chunkWrites, count]
    · cases eight
      · have zero : getCount s = 0 := by
          apply BitVec.eq_of_toNat_eq
          simp [chunkWidth, n] at fits
          change (getCount s).toNat = 0
          omega
        refine ⟨_, _, returnFromTail base s pc ready.1 ready.2.1 zero,
          by simp, ready.1, rfl, rfl, finish s good zero, ?_⟩
        rw [loopTrace, if_neg (show ¬ chunkWidth false ≤ (getCount s).toNat from fits)]
        rfl
      · have small : (getCount s).toNat < 8 := by simp [chunkWidth] at fits; omega
        let next := (s.setPState (comparison s)).setPC (site base 7)
        have nextReady : LoopReady base next := ready
        have nextCount : (getCount next).toNat = n := hn
        have pc' : next.pc = site base (chunkHead false) := rfl
        have smallerMeasure : measure next false < m := by
          rw [← hmeasure]
          simp [measure, nextCount, hn]
        obtain ⟨rest, out, exec, bound, live, ret, status, keeps, trace⟩ :=
          ih _ smallerMeasure next false nextReady pc' (tail s good) rfl
        refine ⟨_, out, followedBy (tailEntry base s pc ready.1 ready.2.1 small) exec,
          ?_, live, ret, status, keeps, ?_⟩
        · simp [nextCount] at bound ⊢
          omega
        · rw [loopTrace, if_neg (show ¬ chunkWidth true ≤ (getCount s).toNat from fits), trace]
          rfl

theorem loopExit : LoopExitExpected := by
  intro base s eight ready pc
  obtain ⟨events, out, exec, bound, live, ret, status, _, _⟩ :=
    loopWith base (fun _ => True) (fun _ => True) (by simp) (by simp) (by simp) s eight ready pc trivial
  exact ⟨events, out, exec, bound, live, ret, status⟩

theorem termination : TerminationExpected := by
  intro base s pc live img readCount count perms separate
  let next := (s.writeReg64 .x2 count).setPC (site base 1)
  have countEq : getCount next = count := by
    simp [next, getCount, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have srcEq : getSrc next = getSrc s := by
    simp [next, getSrc, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have dstEq : getDst next = getDst s := by
    simp [next, getDst, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have linkEq : next.readReg64 .lr = s.readReg64 .lr := by
    simp [next, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have ready : LoopReady base next := by
    unfold LoopReady
    rw [countEq, srcEq, dstEq]
    exact ⟨live, img, perms, separate⟩
  obtain ⟨events, out, execute, bound, running, ret, status⟩ := loopExit base next true ready rfl
  refine ⟨_, out, followedBy (entry base s pc live img readCount) execute, ?_, running, ret.trans linkEq, status⟩
  simp [countEq] at bound
  simp
  omega

private theorem readDifferent (m : Memory) (p q : Address) (b : BitVec 8) (h : q ≠ p) :
    (m.write8 p b).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, h]

private theorem readSame (m : Memory) (p : Address) (b : BitVec 8) :
    (m.write8 p b).read8 p = b := by
  simp [Memory.read8, Memory.write8]

private theorem differentOffset (p : Address) (a b : BitVec 64) (h : a ≠ b) :
    p + a ≠ p + b := by
  intro eq
  apply h
  bv_omega

theorem chunkBytes : ChunkBytesExpected := by
  intro s eight
  cases eight
  · constructor
    · intro j hj
      have : j = 0 := by simp [chunkWidth] at hj; omega
      subst j
      simp [address, chunkMemory, chunkValue, readSame]
    · intro p apart
      have h : p ≠ getDst s := by simpa [address] using apart 0 (by decide)
      simp [chunkMemory, readDifferent, h]
  · constructor
    · intro j hj
      have bound : j < 8 := hj
      have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [chunkMemory, chunkValue, Memory.write64, Memory.read64, address, readSame,
          readDifferent, differentOffset, BitVec.ofNat_eq_ofNat]
      all_goals
        generalize s.mem.read8 (getSrc s) = b0
        generalize s.mem.read8 (getSrc s + 1#64) = b1
        generalize s.mem.read8 (getSrc s + 2#64) = b2
        generalize s.mem.read8 (getSrc s + 3#64) = b3
        generalize s.mem.read8 (getSrc s + 4#64) = b4
        generalize s.mem.read8 (getSrc s + 5#64) = b5
        generalize s.mem.read8 (getSrc s + 6#64) = b6
        generalize s.mem.read8 (getSrc s + 7#64) = b7
        bv_decide
    · intro p apart
      have disjoint (i : Fin 8) : p ≠ getDst s + BitVec.ofNat 64 i.val := apart i.val i.isLt
      have p0 : p ≠ getDst s + 0#64 := disjoint 0
      have p1 : p ≠ getDst s + 1#64 := disjoint 1
      have p2 : p ≠ getDst s + 2#64 := disjoint 2
      have p3 : p ≠ getDst s + 3#64 := disjoint 3
      have p4 : p ≠ getDst s + 4#64 := disjoint 4
      have p5 : p ≠ getDst s + 5#64 := disjoint 5
      have p6 : p ≠ getDst s + 6#64 := disjoint 6
      have p7 : p ≠ getDst s + 7#64 := disjoint 7
      simp [BitVec.add_zero] at p0
      simp [chunkMemory, Memory.write64, readDifferent, p0, p1, p2, p3, p4, p5, p6, p7]

private theorem frameTrans {s t u : State} (first : Frame s t) (second : Frame t u) : Frame s u := by
  constructor
  · intro i h0 h1 h2 h3
    exact (second.1 i h0 h1 h2 h3).trans (first.1 i h0 h1 h2 h3)
  · have h := congrArg (fun r : State => { r with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem }) second.2
    exact h.trans first.2

private theorem frameChunk (base : Address) (s : State) (eight : Bool) :
    Frame s (chunkAfter base s eight) := by
  have registers (i : BitVec 5) (h0 : i ≠ 0#5) (h1 : i ≠ 1#5) (h2 : i ≠ 2#5) (h3 : i ≠ 3#5) :
      (chunkAfter base s eight).regs.read i = s.regs.read i := by
    cases eight <;> simp [chunkAfter, State.setPC, State.setPState, State.setMem,
      State.writeReg64, RegFile.read, RegFile.write, h0, h1, h2, h3]
  refine ⟨registers, ?_⟩
  cases eight <;> rfl

theorem framedCall : FrameCallExpected := by
  intro base s pc live img readCount count perms separate dstBound srcBound disjoint
  let next := (s.writeReg64 .x2 count).setPC (site base 1)
  have countEq : getCount next = count := by
    simp [next, getCount, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have srcEq : getSrc next = getSrc s := by
    simp [next, getSrc, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have dstEq : getDst next = getDst s := by
    simp [next, getDst, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have linkEq : next.readReg64 .lr = s.readReg64 .lr := by
    simp [next, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have ready : LoopReady base next := by
    unfold LoopReady
    rw [countEq, srcEq, dstEq]
    exact ⟨live, img, perms, separate⟩

  let inv (t : State) :=
    ∃ done, done + (getCount t).toNat = count.toNat ∧
      getDst t = address (getDst s) done ∧ getSrc t = address (getSrc s) done ∧
      Copied s.mem.read8 t.mem.read8 (getDst s) (getSrc s) done ∧ Frame s t
  let final (t : State) := Copied s.mem.read8 t.mem.read8 (getDst s) (getSrc s) count.toNat ∧ Frame s t
  have start : inv next := by
    refine ⟨0, by simpa using congrArg BitVec.toNat countEq, by simpa [address] using dstEq,
      by simpa [address] using srcEq, copied_zero _ _ _, ?_⟩
    refine ⟨?_, rfl⟩
    intro i _ _ h2 _
    simp [next, State.setPC, State.writeReg64, RegFile.read, RegFile.write, h2]
  have step (t : State) (eight : Bool) (h : inv t) (fits : chunkWidth eight ≤ (getCount t).toNat) :
      inv (chunkAfter base t eight) := by
    obtain ⟨done, todo, dst, src, bytes, frame⟩ := h
    let n := chunkWidth eight
    refine ⟨done + n, ?_, ?_, ?_, ?_, frameTrans frame (frameChunk base t eight)⟩
    · rw [chunkRemaining _ _ _ fits]
      dsimp [n]
      omega
    · rw [chunkWrites, dst, addressShift]
    · rw [chunkReads, src, addressShift]
    · apply extend dstBound srcBound (.inr disjoint) bytes (by dsimp [n]; omega)
      · intro j hj
        have copied := (chunkBytes t eight).1 j hj
        rw [dst, src, addressShift, addressShift] at copied
        exact copied
      · intro p apart
        apply (chunkBytes t eight).2
        intro j hj
        rw [dst, addressShift]
        exact apart j hj
  have tail (t : State) (h : inv t) :
      inv ((t.setPState (comparison t)).setPC (site base 7)) := h
  have finish (t : State) (h : inv t) (zero : getCount t = 0) :
      final ((t.writeReg64 .x0 0).setPC (t.readReg64 .lr)) := by
    obtain ⟨done, remaining, _, _, bytes, frame⟩ := h
    have eq : done = count.toNat := by simpa [zero] using remaining
    subst done
    refine ⟨bytes, frameTrans frame ⟨?_, rfl⟩⟩
    intro i h0 _ _ _
    simp [State.setPC, State.writeReg64, RegFile.read, RegFile.write, h0]
  obtain ⟨events, out, execute, bound, running, ret, status, bytes, trace⟩ :=
    loopWith base inv final step tail finish next true ready rfl start
  have observed : events = loopTrace base (getDst s) (getSrc s) count.toNat true := by
    rw [trace, countEq, dstEq, srcEq]
  rw [observed] at execute
  refine ⟨out, followedBy (entry base s pc live img readCount) execute, ?_,
    running, ret.trans linkEq, status, bytes⟩
  unfold expectedTrace
  rw [← observed]
  simp [countEq] at bound
  simp
  omega

theorem traceCall : TraceCallExpected := by
  intro base s pc live img readCount count perms separate dstBound srcBound disjoint
  obtain ⟨out, execute, bound, running, ret, status, bytes, _⟩ :=
    framedCall base s pc live img readCount perms separate dstBound srcBound disjoint
  exact ⟨out, execute, bound, running, ret, status, bytes⟩

theorem call : CallExpected := by
  intro base s pc live img readCount count perms separate dstBound srcBound disjoint
  obtain ⟨out, execute, bound, running, ret, status, bytes⟩ :=
    traceCall base s pc live img readCount perms separate dstBound srcBound disjoint
  exact ⟨_, out, execute, bound, running, ret, status, bytes⟩

/-- A caller that resumes after the copy retains its memory permissions.
    A store can clear a lazy-free mark, so readability is monotone. -/
theorem accessCall (base : Address) (s : State) (pc : s.pc = base) (live : s.status = .Running)
    (img : HasImage base s.mem) (readCount : s.mem.canRead (getCount s) 8 = true)
    (perms : ∀ i width, i + width ≤ (s.mem.read64 (getCount s)).toNat →
      s.mem.canRead (address (getSrc s) i) width = true ∧
      s.mem.canWrite (address (getDst s) i) width = true)
    (separate : ∀ i, i < (s.mem.read64 (getCount s)).toNat → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address base j) :
    ∃ t, Executes base (expectedTrace base (getDst s) (getSrc s) (getCount s)
      (s.mem.read64 (getCount s)).toNat) s t ∧
      (∀ v, t.mem.perm v = s.mem.perm v) ∧
      (∀ v w, s.mem.canRead v w = true → t.mem.canRead v w = true) := by
  let count := s.mem.read64 (getCount s)
  let next := (s.writeReg64 .x2 count).setPC (site base 1)
  have countEq : getCount next = count := by
    simp [next, getCount, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have srcEq : getSrc next = getSrc s := by
    simp [next, getSrc, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have dstEq : getDst next = getDst s := by
    simp [next, getDst, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have ready : LoopReady base next := by
    unfold LoopReady
    rw [countEq,srcEq,dstEq]
    exact ⟨live,img,perms,separate⟩
  let inv (t : State) := (∀ v, t.mem.perm v = s.mem.perm v) ∧
    (∀ v w, s.mem.canRead v w = true → t.mem.canRead v w = true)
  have step (t : State) (eight : Bool) (h : inv t) (_ : chunkWidth eight ≤ (getCount t).toNat) :
      inv (chunkAfter base t eight) := by
    have eq : (chunkAfter base t eight).mem = chunkMemory t eight := by cases eight <;> rfl
    unfold inv
    rw [eq]
    refine ⟨fun v => (chunkPermission t eight v).trans (h.1 v),?_⟩
    intro v w read
    have old := h.2 v w read
    simp only [Memory.canRead,Bool.and_eq_true,chunkAllPerm] at old ⊢
    exact ⟨old.1,chunkNoLazy t eight _ _ old.2⟩
  obtain ⟨events,out,run,_,_,_,_,frame,trace⟩ :=
    loopWith base inv inv step (fun _ h => h) (fun _ h _ => h) next true ready rfl
      ⟨fun _ => rfl,fun _ _ h => h⟩
  rw [trace,countEq,dstEq,srcEq] at run
  exact ⟨out,followedBy (entry base s pc live img readCount) run,frame⟩

theorem cellsCall (base : Address) (s : State) (pc : s.pc = base) (live : s.status = .Running)
    (img : HasImage base s.mem) (readCount : s.mem.canRead (getCount s) 8 = true)
    (perms : ∀ i width, i + width ≤ (s.mem.read64 (getCount s)).toNat →
      s.mem.canRead (address (getSrc s) i) width = true ∧
      s.mem.canWrite (address (getDst s) i) width = true)
    (separate : ∀ i, i < (s.mem.read64 (getCount s)).toNat → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address base j) :
    ∃ t, Executes base (expectedTrace base (getDst s) (getSrc s) (getCount s)
      (s.mem.read64 (getCount s)).toNat) s t ∧
      (∀ p, (∀ i < (s.mem.read64 (getCount s)).toNat, p ≠ address (getDst s) i) → t.mem.cells p = s.mem.cells p) := by
  let count := s.mem.read64 (getCount s)
  let next := (s.writeReg64 .x2 count).setPC (site base 1)
  have countEq : getCount next = count := by
    simp [next, getCount, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have srcEq : getSrc next = getSrc s := by
    simp [next, getSrc, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have dstEq : getDst next = getDst s := by
    simp [next, getDst, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
  have ready : LoopReady base next := by
    unfold LoopReady
    rw [countEq,srcEq,dstEq]
    exact ⟨live,img,perms,separate⟩
  let outside (t : State) :=
    ∀ p, (∀ i < count.toNat, p ≠ address (getDst s) i) → t.mem.cells p = s.mem.cells p
  let inv (t : State) :=
    ∃ done, done + (getCount t).toNat = count.toNat ∧
      getDst t = address (getDst s) done ∧ outside t
  have start : inv next := by
    exact ⟨0,by simpa using congrArg BitVec.toNat countEq,by simpa [address] using dstEq,fun _ _ => rfl⟩
  have step (t : State) (eight : Bool) (h : inv t) (fits : chunkWidth eight ≤ (getCount t).toNat) :
      inv (chunkAfter base t eight) := by
    obtain ⟨done,todo,dst,prior⟩ := h
    refine ⟨done + chunkWidth eight,?_,?_,?_⟩
    · rw [chunkRemaining _ _ _ fits];omega
    · rw [chunkWrites,dst,addressShift]
    intro p apart
    have away (j : Nat) (hj : j < chunkWidth eight) : p ≠ address (getDst t) j := by
      rw [dst,addressShift]
      exact apart _ (by omega)
    have eq : (chunkAfter base t eight).mem = chunkMemory t eight := by cases eight <;> rfl
    rw [eq]
    refine Eq.trans ?_ (prior p apart)
    cases eight with
    | false =>
      have other : p ≠ getDst t := by simpa [address] using away 0 (by decide)
      simp [chunkMemory,Memory.write8,other]
    | true =>
      have neq (i : Nat) (hi : i < 8) : p ≠ getDst t + BitVec.ofNat 64 i := away i hi
      have zero : p ≠ getDst t := by simpa using neq 0 (by decide)
      simp [chunkMemory,Memory.write64,Memory.write8,zero,neq 1 (by decide),neq 2 (by decide),
        neq 3 (by decide),neq 4 (by decide),neq 5 (by decide),neq 6 (by decide),neq 7 (by decide)]
  have tail (t : State) (h : inv t) : inv ((t.setPState (comparison t)).setPC (site base 7)) := h
  obtain ⟨events,out,run,_,_,_,_,frame,trace⟩ :=
    loopWith base inv outside step tail (fun _ h _ => by obtain ⟨_,_,_,saved⟩ := h;exact saved)
      next true ready rfl start
  rw [trace,countEq,dstEq,srcEq] at run
  exact ⟨out,followedBy (entry base s pc live img readCount) run,frame⟩

end Quic.Copy.ARM64
