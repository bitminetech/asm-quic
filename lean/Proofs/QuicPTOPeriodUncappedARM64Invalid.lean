import Expected.QuicPTOPeriodUncappedARM64Invalid

namespace Quic.PTOPeriodUncapped.ARM64
open Arm64

private def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0),
   .addSubImm .W64 .SUBS .xzr (.gpr 1) 2 false,
   .bCond .HI 108,
   .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 2280),
   .bitfield .W64 .UBFM (.gpr 4) (.gpr 3) 62 63,
   .cbz .W64 true (.gpr 4) 96,
   .bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 62 61,
   .moveWide .W64 .MOVZ (.gpr 4) 1000 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 4) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 3) (.gpr 3) (.gpr 4) .CS,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2272),
   .addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0,
   .bCond .CS 68,
   .addSubImm .W64 .SUBS .xzr (.gpr 1) 2 false,
   .bCond .NE 16,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2096),
   .addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0,
   .bCond .CS 48,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2296),
   .moveWide .W64 .MOVZ (.gpr 5) 64 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0,
   .bCond .CS 32,
   .dataProc2 .W64 .LSLV (.gpr 5) (.gpr 3) (.gpr 4),
   .dataProc2 .W64 .LSRV (.gpr 6) (.gpr 5) (.gpr 4),
   .addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0,
   .bCond .NE 16,
   .str .X64 (.gpr 5) (.Offset (.gpr 2) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 2 0,
   .ret (.gpr 30)]

private def inst (i : Fin words.length) : Instr := instructions[i.val]'(by exact i.isLt)

private theorem imageDecodes : words.map decode = instructions.map some := by decide +kernel

private theorem decoded (i : Fin words.length) :
    decode words[i.val] = some (inst i) := by
  have same := congrArg (fun ws : List (Option Instr) => ws[i.val]?) imageDecodes
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt), Option.map_some,
    Option.some.injEq] at same
  exact same

private theorem fetchedStep (base : Word) (s u : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base i.val) (ev : observe s (inst i) = event)
    (exec : (program base).evalInst (inst i) s = u)
    (rest : Fetched (program base) u trace t) :
    Fetched (program base) s (event :: trace) t := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have fetch : (program base).fetchMem s.mem s.pc = some (inst i) := by
    rw [pc]
    simp only [addr, program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
    rfl
  rw [← ev]
  rw [← exec] at rest
  exact .next running fetch rest

private def get (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)
private def put (s : State) (r : BitVec 5) (v : Word) := s.writeReg64 (.gpr r) v
private def cmp (a b : Word) := (AddWithCarry64 a (~~~b) true).2
private def atPC (base : Word) (n : Nat) (s : State) := s.setPC (addr base n)

private theorem cmpCarry (a b : Word) : (cmp a b).c = decide (b.toNat ≤ a.toNat) := by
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

private theorem cmpZero (a b : Word) : (cmp a b).z = decide (a.toNat = b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have maxA := a.isLt
    have maxB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (sum.setWidth 64 == 0#64) = _
  have resultNat : (sum.setWidth 64).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := by
    rw [BitVec.toNat_setWidth, sumNat]
  by_cases h : a.toNat = b.toNat
  · have he : sum.setWidth 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have bounded := b.isLt
      rw [resultNat]
      change _ = 0
      omega
    simp [he, h]
  · have he : sum.setWidth 64 ≠ 0#64 := by
      intro hzero
      have result := congrArg BitVec.toNat hzero
      rw [resultNat] at result
      change _ = 0 at result
      have maxA := a.isLt
      have maxB := b.isLt
      omega
    simp [he, h]

private theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (get s b + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (put s d (s.mem.read64 (get s b + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, show
      s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true from allowed, State.writeReg, get, put]

private theorem pcAdvance (base : Word) (n : Nat) (s : State) (h : s.pc = addr base n) :
    s.advancePC = atPC base (n + 1) s := by
  simp [State.advancePC, State.setPC, atPC, addr, h, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem branchTo (base : Word) (i j : Nat) (s : State) (h : s.pc = addr base i)
    (d : Word) (hd : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + d) = atPC base j s := by
  simp only [atPC, h, addr, BitVec.add_assoc, hd]

private theorem spaceHi (space : Word) (bad : 2 < space.toNat) :
    ConditionHolds .HI (cmp space 2) = true := by
  simp only [ConditionHolds, cmpCarry, cmpZero, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  change (2 ≤ space.toNat) ∧ ¬ space.toNat = 2
  omega

/-- Preserve the raw register file slot as well as the architectural
    register view, where reading XZR alone cannot distinguish its value. -/
def platform (s : State) := (ambient s, s.regs.read 31)

def PlatformReturn (s t : State) : Prop :=
  t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (result (inputs s)).1 ∧
    (∀ r : BitVec 5, 7 ≤ r.toNat → ptr t r = ptr s r) ∧ platform t = platform s

theorem PlatformReturn.normal {s t : State} (h : PlatformReturn s t) : NormalReturn s t := by
  obtain ⟨pc,sp,live,ret,regs,eq⟩ := h
  exact ⟨pc,sp,live,ret,regs,congrArg Prod.fst eq⟩

theorem PlatformReturn.reserved {s t : State} (h : PlatformReturn s t) :
    t.regs.read 31 = s.regs.read 31 :=
  congrArg Prod.snd h.2.2.2.2.2

theorem invalidSpace (base : Word) (s : State) (e : Entry base s) (bad : 2 < (inputs s).space.toNat) :
    ∃ t, Fetched (program base) s
      [(addr base 0, some (ptr s 1, 8), none), (addr base 1, none, none),
       (addr base 2, none, none), (addr base 29, none, none), (addr base 30, none, none)] t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let space := (inputs s).space
  let q1 := atPC base 1 (put s 1 space)
  let q2 := atPC base 2 (q1.setPState (cmp space 2))
  let q29 := atPC base 29 q2
  let q30 := atPC base 30 (put q29 0 2)
  let t := q30.setPC (ptr s 30)
  refine ⟨t, ?_, ?_, ?_⟩
  · apply fetchedStep base s q1 ⟨0, by decide⟩ e.image e.running
    · simpa [addr] using e.pc
    · change (s.pc, some (ptr s 1 + 0, 8), none) = _
      simp [e.pc, addr]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) s = q1
      rw [wordLoad base s 1 1 0 (by change s.mem.canRead (ptr s 1 + 0#64) 8 = true; simpa only [BitVec.add_zero] using e.readSpace)]
      rw [pcAdvance base 0 _ (by simpa [addr] using e.pc)]
      change atPC base 1 (put s 1 (s.mem.read64 (ptr s 1 + 0#64))) = q1
      rw [BitVec.add_zero]
      rfl
    apply fetchedStep base q1 q2 ⟨1, by decide⟩ e.image e.running rfl rfl
    · change (q1.setPState (cmp space 2)).advancePC = _
      rw [pcAdvance base 1 _ rfl]
    apply fetchedStep base q2 q29 ⟨2, by decide⟩ e.image e.running rfl rfl
    · change (program base).evalInst (.bCond .HI 108) q2 = _
      simp only [Program.evalInst, execInstWithSvc, show ConditionHolds .HI q2.pstate = true
        from spaceHi space bad, if_true]
      exact branchTo base 2 29 q2 rfl 108 rfl
    apply fetchedStep base q29 q30 ⟨29, by decide⟩ e.image e.running rfl rfl
    · change (put q29 0 2).advancePC = _
      rw [pcAdvance base 29 _ rfl]
    apply fetchedStep base q30 t ⟨30, by decide⟩ e.image e.running rfl rfl
    · rfl
    exact .done t
  · have h : (result (inputs s)) = (2, none) := by
      simp [result, period, show ¬ (inputs s).space.toNat ≤ 2 by omega]
    simp only [referenceMemory, h]
    rfl
  · have h : (result (inputs s)) = (2, none) := by
      simp [result, period, show ¬ (inputs s).space.toNat ≤ 2 by omega]
    refine ⟨rfl, rfl, e.running, ?_, ?_, rfl⟩
    · rw [h]
      rfl
    · intro r hr
      have h0 : r ≠ 0#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (0#5).toNat) hr
      have h1 : r ≠ 1#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (1#5).toNat) hr
      simp [t, q30, q29, q2, q1, ptr, atPC, put, State.setPC, State.setPState,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h0, h1]

theorem invalid_space_equal : ExpectedInvalidSpace := by
  intro base s e bad
  obtain ⟨t,run,mem,done⟩ := invalidSpace base s e bad
  exact ⟨t,run,mem,done.normal⟩

#print axioms invalid_space_equal

end Quic.PTOPeriodUncapped.ARM64
