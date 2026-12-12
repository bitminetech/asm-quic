import Expected.QuicOnVNARM64
import Proofs.QuicOnVNReference
import Std.Tactic.BVDecide

namespace Quic.OnVN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Fits)

abbrev g (n : BitVec 5) : Reg := .gpr n

def instructions : List Instr :=
  [.ldr .W64 .X64 false (g 2) (.Offset (g 2) 0),
   .cbz .W64 false (g 2) 124,
   .logicalImm .W64 .ANDS .xzr (g 2) 3,
   .bCond .NE 116,
   .ldr .W64 .X64 false (g 3) (.Offset (g 1) 16),
   .cbz .W64 true (g 3) 108,
   .ldr .W64 .X64 false (g 3) (.Offset (g 1) 8),
   .addSubImm .W64 .SUBS .xzr (g 3) 1 false,
   .bCond .NE 96,
   .ldr .W64 .X64 false (g 4) (.Offset (g 1) 72),
   .logicalImm .W64 .ANDS .xzr (g 4) 6144,
   .bCond .NE 84,
   .moveWide .W32 .MOVZ (g 5) 256 16,
   .ldr .W32 .W32 false (g 3) (.Offset (g 0) 0),
   .addSubShift .W32 .SUBS .xzr (g 3) (g 5) .LSL 0,
   .bCond .EQ 68,
   .addSubImm .W64 .ADD (g 0) (g 0) 4 false,
   .addSubImm .W64 .SUBS (g 2) (g 2) 4 false,
   .bCond .NE (-20),
   .logicalImm .W64 .ORR (g 4) (g 4) 4,
   .logicalImm .W64 .AND (g 4) (g 4) (~~~512),
   .str .X64 (g 4) (.Offset (g 1) 72),
   .moveWide .W64 .MOVZ (g 3) 4 0,
   .str .X64 (g 3) (.Offset (g 1) 8),
   .str .X64 .xzr (.Offset (g 1) 80),
   .moveWide .W64 .MOVZ (g 3) 7 0,
   .str .X64 (g 3) (.Offset (g 1) 88),
   .str .X64 .xzr (.Offset (g 1) 2296),
   .moveWide .W64 .MOVN (g 3) 0 0,
   .str .X64 (g 3) (.Offset (g 1) 2304),
   .str .X64 .xzr (.Offset (g 1) 2336),
   .str .X64 (g 3) (.Offset (g 1) 2344),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30)]

theorem decodeImage : words.map decode = instructions.map some := by
  decide +kernel

theorem fetchImage (h : Image base m) (i : Fin words.length) :
    (program base).fetchMem m (site base i.val) = some instructions[i.val] := by
  obtain ⟨aligned, executable, word⟩ := h i
  have atSite := congrArg (fun xs : List (Option Instr) => xs[i.val]?) decodeImage
  dsimp only at atSite
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
  have parsed := Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, parsed]
  rfl

theorem deterministic (a : Steps base resume s xs t) (b : Steps base resume s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | returned _ reached =>
    cases b with
    | returned => exact ⟨rfl, rfl⟩
    | step h => exact (h reached).elim
  | step h _ fetch _ ih =>
    cases b with
    | returned _ reached => exact (h reached).elim
    | step _ _ fetch' rest =>
      cases Option.some.inj (fetch.symm.trans fetch')
      rcases ih rest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem ordinary (h : Steps base resume s trace t) :
    ∀ e ∈ trace, e.fetch.kind = .fetch := by
  induction h with
  | returned => simp
  | @step _ _ i _ _ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · cases i <;> rfl
    · exact ih e tail

private theorem stepAt (i : Fin words.length) (pc : s.pc = site base i.val)
    (away : s.pc ≠ resume) (live : s.status = .Running) (loaded : Image base s.mem)
    {rest : List Observation} {next t : State}
    (executed : (program base).evalInst instructions[i.val] s = next)
    (h : Steps base resume next rest t) :
    Steps base resume s (observe instructions[i.val] s :: rest) t := by
  have fetched := fetchImage loaded i
  rw [← pc] at fetched
  apply Steps.step away live fetched
  simpa only [executed] using h

private theorem site_no_wrap (h : (Region.mk base n).Valid) (hi : i < n) :
    (atOffset base i).toNat = base.toNat + i := by
  have bound : base.toNat + i < 2^64 := by unfold Region.Valid at h; dsimp at h; omega
  have small : i < 2^64 := by omega
  simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bound]

private theorem siteNotReturn {os : OS} {l : Quic.Put24.Contract.Load os.profile}
    (h : Loaded os l s) {i : Nat} (hi : i < 34) :
    site l.actualEntry i ≠ returnAddress l := by
  intro reached
  apply h.geometry.resume
  change (code os.profile (key l s)).Contains (returnAddress l)
  rw [← reached]
  have hc := h.geometry.valid (code os.profile (key l s)) (by simp [sharedLoans])
  have hn : 4 * i < codeLength os.profile := by
    cases os <;> change 4 * i < 136 <;> omega
  have arith := site_no_wrap (by exact hc) hn
  change (atOffset l.actualEntry (4*i)).toNat = l.actualEntry.toNat + 4*i at arith
  change l.actualEntry.toNat ≤ (atOffset l.actualEntry (4*i)).toNat ∧
    (atOffset l.actualEntry (4*i)).toNat < l.actualEntry.toNat + codeLength os.profile
  rw [arith]
  omega

private theorem frameSelf (s : State) : frame s s := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases s
  rfl

private theorem frameTrans {s t u : State} (a : frame s t) (b : frame t u) : frame s u := by
  refine ⟨fun r h => (b.1 r h).trans (a.1 r h), ?_⟩
  have copied := congrArg (fun x : State => {x with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) b.2
  exact copied.trans a.2

private theorem framePC (s : State) (pc : Word) : frame s (s.setPC pc) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases s
  rfl

private theorem frameMem (s : State) (m : Memory) : frame s (s.setMem m) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases s
  rfl

private theorem framePS (s : State) (p : PState) : frame s (s.setPState p) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases s
  rfl

private theorem frameReg (s : State) (r : BitVec 5) (v : Word) (h : r.toNat ≤ 5) :
    frame s (s.writeReg64 (g r) v) := by
  have low : r ≠ 31#5 := by
    intro re
    subst r
    contradiction
  refine ⟨?_, ?_⟩
  · intro q qr
    have apart : q ≠ r := by intro e; subst q; omega
    simp [State.writeReg64, RegFile.read, RegFile.write, low, apart]
  · simp only [State.writeReg64]

private theorem frameIf {s t : State} (p : Prop) [Decidable p] (h : frame s t) :
    frame s (if p then t else s) := by
  by_cases b : p
  · simpa only [if_pos b] using h
  · simpa only [if_neg b] using frameSelf s

private theorem finish (i : Fin words.length) (pc : s.pc = site base i.val)
    (away : ∀ j < 34, site base j ≠ resume)
    (atReturn : i.val = 32)
    (h : Image base s.mem) (live : s.status = .Running)
    (link : reg s 30 = resume) :
    ∃ t, Steps base resume s [⟨⟨.fetch, site base 32, 4⟩, none, none⟩,
        ⟨⟨.fetch, site base 33, 4⟩, none, none⟩] t ∧
      reg t 0 = 0 ∧ t.pc = resume ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ frame s t := by
  have eq : i = ⟨32, by decide⟩ := Fin.ext atReturn
  subst i
  let next := (s.writeReg64 (g 0) 0).setPC (site base 33)
  have mov : (program base).evalInst instructions[32] s = next := by
    simp [instructions, Program.evalInst, execInstWithSvc, execMoveWide, next,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, g, pc, site, atOffset, BitVec.add_assoc]
  have ret : (program base).evalInst instructions[33] next = next.setPC resume := by
    simp [instructions, Program.evalInst, execInstWithSvc, next, State.setPC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, g]
    exact link
  refine ⟨next.setPC resume, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · have first : observe instructions[32] s = ⟨⟨.fetch, site base 32, 4⟩, none, none⟩ := by
      simpa only [observe, instructions, List.getElem_cons_succ, List.getElem_cons_zero] using
        congrArg (fun a => (⟨⟨.fetch, a, 4⟩, none, none⟩ : Observation)) pc
    rw [← first]
    have second : observe instructions[33] next = ⟨⟨.fetch, site base 33, 4⟩, none, none⟩ := rfl
    rw [← second]
    apply stepAt ⟨32, by decide⟩ pc (pc ▸ away 32 (by decide)) live h mov
    apply stepAt (s := next) ⟨33, by decide⟩ rfl (away 33 (by decide)) live h ret
    exact Steps.returned _ rfl
  · rfl
  · exact frameTrans (frameReg s 0 0 (by decide)) (frameTrans (framePC _ _) (framePC _ _))

private theorem load64 (readable : s.mem.canRead (reg s src + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (g dst) (.Offset (g src) off)) s =
      (s.writeReg64 (g dst) (s.mem.read64 (reg s src + off))).setPC (s.pc + 4) := by
  have readable' : s.mem.canRead ((if src = 31#5 then 0#64 else s.regs.read src) + off) 8 = true := by
    simpa [State.readReg64] using readable
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.readSized, State.readReg64, State.writeReg64,
    State.writeReg, State.advancePC, State.setPC, readable', g]

private theorem cbZero (s : State) (off : Word) (src : BitVec 5) :
    (program base).evalInst (.cbz .W64 false (g src) off) s =
      s.setPC (if reg s src = 0 then s.pc + off else s.pc + 4) := by
  by_cases h : reg s src = 0#64 <;>
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC, g, h]

private def readTrace (base : Word) (n : Nat) (addr : Word) (w : Nat) : Observation :=
  ⟨⟨.fetch, site base n, 4⟩, some (addr,w), none⟩

private def plain (base : Word) (n : Nat) : Observation :=
  ⟨⟨.fetch, site base n, 4⟩, none, none⟩

theorem emptyList (h : Loaded os l s) (lengthZero : s.mem.read64 (reg s 2) = 0) :
    ∃ t, Steps l.actualEntry (returnAddress l) s
      [readTrace l.actualEntry 0 (reg s 2) 8, plain l.actualEntry 1,
       plain l.actualEntry 32, plain l.actualEntry 33] t ∧
      reg t 0 = 0 ∧ t.pc = returnAddress l ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ frame s t := by
  let base := l.actualEntry
  let resume := returnAddress l
  have away (i : Nat) (hi : i < 34) : site base i ≠ resume := siteNotReturn h hi
  let readState := (s.writeReg64 (g 2) 0).setPC (site base 1)
  let finishState := readState.setPC (site base 32)
  have pc : s.pc = site base 0 := by simpa [base, site, atOffset] using h.pc
  have read : (program base).evalInst instructions[0] s = readState := by
    have hr : s.mem.canRead (reg s 2 + 0) 8 = true := by simpa using h.countRead
    rw [show instructions[0] = .ldr .W64 .X64 false (g 2) (.Offset (g 2) 0) from rfl,
      load64 hr]
    change (s.writeReg64 (g 2) (s.mem.read64 (reg s 2 + 0))).setPC (s.pc + 4) = _
    have value : s.mem.read64 (reg s 2 + 0) = 0 := by simpa using lengthZero
    rw [value]
    simp [readState, pc, site, atOffset]
  have branch : (program base).evalInst instructions[1] readState = finishState := by
    rw [show instructions[1] = .cbz .W64 false (g 2) 124 from rfl, cbZero]
    simp [readState, finishState, State.writeReg64, State.readReg64, State.setPC,
      RegFile.write, RegFile.read, site, atOffset, BitVec.add_assoc]
  have link : reg finishState 30 = resume := by
    simpa [finishState, readState, State.writeReg64, State.readReg64, State.setPC,
      RegFile.write, RegFile.read, g] using h.link
  obtain ⟨t, steps, result⟩ := finish ⟨32, by decide⟩ rfl away rfl (by exact h.image)
    (by exact h.live) link
  obtain ⟨rr, tpc, tmem, tlive, tsp, fr⟩ := result
  refine ⟨t, ?_, rr, tpc, tmem, tlive, tsp, ?_⟩
  rotate_left
  · exact frameTrans (frameReg s 2 0 (by decide))
      (frameTrans (framePC _ _) (frameTrans (framePC _ _) fr))
  have ev0 : observe instructions[0] s = readTrace base 0 (reg s 2) 8 := by
    simp [observe, instructions, pc, readTrace, evalAddrMode, g]
  rw [← ev0]
  have ev1 : observe instructions[1] readState = plain base 1 := rfl
  rw [← ev1]
  apply stepAt ⟨0, by decide⟩ pc (pc ▸ away 0 (by decide)) h.live h.image read
  exact stepAt (s := readState) ⟨1, by decide⟩ rfl (away 1 (by decide)) h.live h.image branch steps

private theorem addSubValue64 (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem addSubValue32 (x y : BitVec 32) :
    (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry32, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#32 + (~~~y + x) = (1#32 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#32 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#32) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem cmpZero64 (x y : Word) :
    (AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
  change ((AddWithCarry64 x (~~~y) true).1 == 0) = _
  rw [addSubValue64]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

private theorem cmpZero32 (x y : BitVec 32) :
    (AddWithCarry32 x (~~~y) true).2.z = (x == y) := by
  change ((AddWithCarry32 x (~~~y) true).1 == 0) = _
  rw [addSubValue32]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

theorem readOne (m : Memory) (a : Word) :
    (m.read32 a == 0x01000000#32) =
      versionOne (UInt8.ofBitVec (m.read8 a)) (UInt8.ofBitVec (m.read8 (a + 1)))
        (UInt8.ofBitVec (m.read8 (a + 2))) (UInt8.ofBitVec (m.read8 (a + 3))) := by
  simp only [Memory.read32, BitVec.add_zero, versionOne]
  generalize m.read8 a = b0
  generalize m.read8 (a + 1) = b1
  generalize m.read8 (a + 2) = b2
  generalize m.read8 (a + 3) = b3
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, beq_iff_eq]
  change b3 ++ b2 ++ b1 ++ b0 = 0x01000000#32 ↔
    ((UInt8.ofBitVec b0 = UInt8.ofBitVec 0#8 ∧ UInt8.ofBitVec b1 = UInt8.ofBitVec 0#8) ∧
    UInt8.ofBitVec b2 = UInt8.ofBitVec 0#8) ∧ UInt8.ofBitVec b3 = UInt8.ofBitVec 1#8
  have inject (u v : BitVec 8) : UInt8.ofBitVec u = UInt8.ofBitVec v ↔ u = v :=
    ⟨fun h => congrArg UInt8.toBitVec h, fun h => congrArg UInt8.ofBitVec h⟩
  simp only [inject]
  have splitAppend {n m : Nat} {x y : BitVec n} {u v : BitVec m} (h : x ++ u = y ++ v) :
      x = y ∧ u = v := by
    constructor
    · simpa only [BitVec.extractLsb'_append_eq_left] using
        congrArg (fun b : BitVec (n + m) => b.extractLsb' m n) h
    · simpa only [BitVec.extractLsb'_append_eq_right] using
        congrArg (fun b : BitVec (n + m) => b.extractLsb' 0 m) h
  constructor
  · intro h
    change b3 ++ b2 ++ b1 ++ b0 = 1#8 ++ 0#8 ++ 0#8 ++ 0#8 at h
    obtain ⟨h, h0⟩ := splitAppend h
    obtain ⟨h, h1⟩ := splitAppend h
    obtain ⟨h3, h2⟩ := splitAppend h
    exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    rfl

private theorem load32 (readable : s.mem.canRead (reg s 0) 4 = true) :
    (program base).evalInst instructions[13] s =
      (s.writeReg64 (g 3) ((s.mem.read32 (reg s 0)).zeroExtend 64)).setPC (s.pc + 4) := by
  have r : s.mem.canRead (s.regs.read 0#5) 4 = true := readable
  simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, State.readReg64,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, r, g]

private theorem increment (x : Word) : (AddWithCarry64 x 4#64 false).1 = x + 4#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private def testPS (s : State) : PState :=
  (AddWithCarry32 (s.mem.read32 (reg s 0)) (~~~0x01000000) true).2

private def loadedVersion (base : Word) (s : State) : State :=
  (s.writeReg64 (g 3) ((s.mem.read32 (reg s 0)).zeroExtend 64)).setPC (site base 14)

private def comparedVersion (base : Word) (s : State) : State :=
  ((loadedVersion base s).setPState (testPS s)).setPC (site base 15)

private def isMatch (s : State) : Bool := s.mem.read32 (reg s 0) == 0x01000000#32

private def scanResult (base : Word) (s : State) : State :=
  let cmp := comparedVersion base s
  if isMatch s then cmp.setPC (site base 32)
  else
    let advanced := cmp.writeReg64 (g 0) (reg s 0 + 4)
    let countDown := advanced.writeReg64 (g 2) (reg s 2 - 4)
    let flags := (AddWithCarry64 (reg s 2) (~~~4) true).2
    (countDown.setPState flags).setPC (site base (if reg s 2 = 4 then 19 else 13))

private def scanEvents (base : Word) (s : State) : List Observation :=
  [readTrace base 13 (reg s 0) 4, plain base 14, plain base 15] ++
  if isMatch s then [] else [plain base 16, plain base 17, plain base 18]

set_option maxHeartbeats 2000000 in
theorem scanChunk (pc : s.pc = site base 13) (live : s.status = .Running)
    (h : Image base s.mem) (readable : s.mem.canRead (reg s 0) 4 = true)
    (v1 : reg s 5 = 0x01000000#64)
    (away : ∀ i < 34, site base i ≠ resume)
    (tail : Steps base resume (scanResult base s) tr t) :
    Steps base resume s (scanEvents base s ++ tr) t := by
  have read : (program base).evalInst instructions[13] s = loadedVersion base s := by
    rw [load32 readable, pc]
    simp [loadedVersion, site, atOffset, BitVec.add_assoc]
  have cmp : (program base).evalInst instructions[14] (loadedVersion base s) = comparedVersion base s := by
    have fixed : s.regs.regs 5#5 = 0x01000000#64 := v1
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
      State.readReg32, State.readReg64, State.readReg, State.setPC, State.setPState,
      State.writeReg64, State.writeReg, State.advancePC, RegFile.read, RegFile.write,
      loadedVersion, comparedVersion, testPS, shiftVal, shift32, g, fixed, site, atOffset,
      BitVec.add_assoc]
  have branch : (program base).evalInst instructions[15] (comparedVersion base s) =
      (comparedVersion base s).setPC (site base (if isMatch s then 32 else 16)) := by
    have z : (testPS s).z = isMatch s := cmpZero32 _ _
    cases hm : isMatch s <;>
      simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, z, hm,
        comparedVersion, State.setPC, State.setPState, State.advancePC, site, atOffset, BitVec.add_assoc]
  have obs0 : observe instructions[13] s = readTrace base 13 (reg s 0) 4 := by
    simp [observe, instructions, pc, readTrace, evalAddrMode]
  have obs1 : observe instructions[14] (loadedVersion base s) = plain base 14 := rfl
  have obs2 : observe instructions[15] (comparedVersion base s) = plain base 15 := rfl
  unfold scanEvents
  simp only [List.cons_append, List.nil_append]
  rw [← obs0, ← obs1, ← obs2]
  apply stepAt ⟨13, by decide⟩ pc (pc ▸ away 13 (by decide)) live h read
  apply stepAt (s := loadedVersion base s) ⟨14, by decide⟩ rfl (away 14 (by decide)) live h cmp
  apply stepAt (s := comparedVersion base s) ⟨15, by decide⟩ rfl (away 15 (by decide)) live h branch
  cases hm : isMatch s with
  | true =>
    simpa only [hm, if_true, List.nil_append, scanResult] using tail
  | false =>
    simp only [Bool.false_eq_true, if_false]
    let a := (comparedVersion base s).setPC (site base 16)
    let b := ((comparedVersion base s).writeReg64 (g 0) (reg s 0 + 4)).setPC (site base 17)
    let c := (((b.writeReg64 (g 2) (reg s 2 - 4)).setPState
      (AddWithCarry64 (reg s 2) (~~~4) true).2)).setPC (site base 18)
    have adv : (program base).evalInst instructions[16] a = b := by
      simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, a, b,
        loadedVersion, comparedVersion, State.writeReg64, State.writeReg, State.setPC,
        State.setPState, State.readReg, State.readReg64, State.advancePC, RegFile.read,
        RegFile.write, g, site, atOffset, increment, BitVec.add_assoc]
    have dec : (program base).evalInst instructions[17] b = c := by
      have sub (x : Word) : (AddWithCarry64 x 18446744073709551611#64 true).1 = x - 4#64 := addSubValue64 x 4
      simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, b, c,
        loadedVersion, comparedVersion, State.writeReg64, State.writeReg, State.setPC,
        State.setPState, State.readReg, State.readReg64, State.advancePC, RegFile.read,
        RegFile.write, g, site, atOffset, sub, BitVec.add_assoc]
    have jump : (program base).evalInst instructions[18] c = scanResult base s := by
      have z : c.pstate.z = (reg s 2#5 == 4#64) := cmpZero64 (reg s 2#5) 4#64
      have cp : c.pc = site base 18 := rfl
      have advance : c.advancePC = c.setPC (site base 19) := by
        simp [State.advancePC, State.setPC, cp, site, atOffset, BitVec.add_assoc]
      have back : c.pc + 18446744073709551596#64 = site base 13 := by
        simp [cp, site, atOffset, BitVec.add_assoc]
      have dest : scanResult base s = c.setPC (site base (if reg s 2#5 = 4#64 then 19 else 13)) := by
        simp [scanResult, hm]
        rfl
      rw [dest]
      by_cases done : reg s 2#5 = 4#64 <;>
        simp [instructions, Program.evalInst, execInstWithSvc, ConditionHolds, z, done, advance, back]
    change Steps base resume a (observe instructions[16] a :: observe instructions[17] b ::
      observe instructions[18] c :: tr) t
    exact stepAt (s := a) (next := b) ⟨16, by decide⟩ rfl (away 16 (by decide)) live h adv
      (stepAt (s := b) (next := c) ⟨17, by decide⟩ rfl (away 17 (by decide)) live h dec
        (stepAt (s := c) (next := scanResult base s) ⟨18, by decide⟩ rfl
          (away 18 (by decide)) live h jump tail))

private def readWire (s : State) (n : Nat) : List UInt8 :=
  wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0) n

private theorem scanResultMem (base : Word) (s : State) : (scanResult base s).mem = s.mem := by
  unfold scanResult
  split <;> rfl

private theorem scanResultRegs (base : Word) (s : State) (hm : isMatch s = false) :
    reg (scanResult base s) 0 = reg s 0 + 4 ∧ reg (scanResult base s) 2 = reg s 2 - 4 ∧
    reg (scanResult base s) 5 = reg s 5 := by
  simp [scanResult, hm, comparedVersion, loadedVersion, State.setPC, State.setPState,
    State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

private theorem scanResultLive (base : Word) (s : State) :
    (scanResult base s).status = s.status := by
  unfold scanResult
  split <;> rfl

private theorem scanResultEq (base : Word) (s : State) (matchWord : isMatch s = true) :
    (scanResult base s).pc = site base 32 := by
  simp [scanResult, matchWord, State.setPC]

private theorem scanResultNe (base : Word) (s : State) (matchWord : isMatch s = false) :
    (scanResult base s).pc = site base (if reg s 2 = 4 then 19 else 13) := by
  simp [scanResult, matchWord, State.setPC]

private theorem readWireFour (s : State) (n : Nat) :
    containsOne (readWire s (n + 4)) =
      (isMatch s || containsOne
        (wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0 + 4) n)) := by
  unfold readWire
  simp only [wireBytes, Function.comp_apply, containsOne.eq_1, BitVec.add_assoc]
  change (versionOne _ (UInt8.ofBitVec (s.mem.read8 (reg s 0 + 1)))
      (UInt8.ofBitVec (s.mem.read8 (reg s 0 + 2)))
      (UInt8.ofBitVec (s.mem.read8 (reg s 0 + 3))) ||
        containsOne (wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0 + 4) n)) = _
  rw [← readOne]
  rfl

private def scanSchedule (base cursor : Word) : List UInt8 → List Observation
  | a :: b :: c :: d :: rest =>
    [readTrace base 13 cursor 4, plain base 14, plain base 15] ++
      if versionOne a b c d then [] else
      [plain base 16, plain base 17, plain base 18] ++ scanSchedule base (cursor+4) rest
  | _ => []

private theorem scanScheduleStep (base : Word) (s : State) (n : Nat) :
    scanSchedule base (reg s 0) (readWire s (n+4)) = scanEvents base s ++
      if isMatch s then [] else scanSchedule base (reg s 0 + 4)
        (wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0 + 4) n) := by
  unfold readWire
  simp only [wireBytes, Function.comp_apply, scanSchedule.eq_1, BitVec.add_assoc]
  change ([_,_,_] ++ if versionOne (UInt8.ofBitVec (s.mem.read8 (reg s 0)))
        (UInt8.ofBitVec (s.mem.read8 (reg s 0+1)))
        (UInt8.ofBitVec (s.mem.read8 (reg s 0+2)))
        (UInt8.ofBitVec (s.mem.read8 (reg s 0+3))) then [] else
      [_,_,_] ++ scanSchedule base (reg s 0+4)
        (wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0+4) n)) = _
  rw [← readOne]
  change (_ ++ if isMatch s then [] else _ ++ _) = _
  unfold scanEvents
  cases isMatch s <;> simp

private theorem scanFrame (base : Word) (s : State) : frame s (scanResult base s) := by
  unfold scanResult
  have cmp : frame s (comparedVersion base s) :=
    frameTrans (frameReg _ 3 _ (by decide)) (frameTrans (framePC _ _)
      (frameTrans (framePS _ _) (framePC _ _)))
  split
  · exact frameTrans cmp (framePC _ _)
  · exact frameTrans cmp (frameTrans (frameReg _ 0 _ (by decide))
      (frameTrans (frameReg _ 2 _ (by decide)) (frameTrans (framePS _ _) (framePC _ _))))

private theorem scanResultFixed (base : Word) (s : State) :
    reg (scanResult base s) 1 = reg s 1 ∧
    reg (scanResult base s) 4 = reg s 4 ∧
    reg (scanResult base s) 30 = reg s 30 ∧
    (scanResult base s).sp = s.sp ∧ (scanResult base s).status = s.status := by
  unfold scanResult
  split <;> simp [comparedVersion, loadedVersion, State.setPC, State.setPState,
    State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

set_option maxHeartbeats 2000000 in
/-- Induct over whole readable four-byte elements, passing the current memory
and cursor to each actual fetched iteration. -/
theorem scanLoop {P : List Observation → State → Prop} (base resume : Word) (s : State) (n : Nat)
    (count : (reg s 2).toNat = 4 * (n + 1))
    (pc : s.pc = site base 13) (live : s.status = .Running)
    (loaded : Image base s.mem)
    (readable : ∀ k, k + 4 ≤ (reg s 2).toNat →
      s.mem.canRead (atOffset (reg s 0) k) 4 = true)
    (v1 : reg s 5 = 0x01000000#64)
    (away : ∀ i < 34, site base i ≠ resume)
    (post : ∀ last, last.mem = s.mem →
      reg last 1 = reg s 1 → reg last 4 = reg s 4 → reg last 30 = reg s 30 →
      last.sp = s.sp → last.status = s.status → frame s last →
      last.pc = site base (if containsOne (readWire s (4 * (n+1))) then 32 else 19) →
      ∃ ev t, Steps base resume last ev t ∧ P ev t) :
    ∃ ev t, Steps base resume s ev t ∧
      ∃ scanned suffix, ev = scanned ++ suffix ∧ scanned.length ≤ 6 * (n+1) ∧
        scanned = scanSchedule base (reg s 0) (readWire s (4*(n+1))) ∧ P suffix t := by
  let next := scanResult base s
  have memNext := scanResultMem base s
  obtain ⟨connNext, flagsNext, linkNext, spNext, statusNext⟩ := scanResultFixed base s
  have liveNext : next.status = .Running := (scanResultLive base s).trans live
  have readNow : s.mem.canRead (reg s 0) 4 = true := by
    simpa [atOffset] using readable 0 (by rw [count]; omega)
  have schedule : scanSchedule base (reg s 0) (readWire s (4*(n+1))) = scanEvents base s ++
      if isMatch s then [] else scanSchedule base (reg s 0+4)
        (wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0+4) (4*n)) := by
    rw [show 4*(n+1) = 4*n + 4 by omega]
    exact scanScheduleStep base s (4*n)
  have outEvent (suffix : List Observation) (t : State)
      (steps : Steps base resume next suffix t) (res : P suffix t)
      (final : scanEvents base s = scanSchedule base (reg s 0) (readWire s (4*(n+1)))) :
      ∃ ev t, Steps base resume s ev t ∧
        ∃ scanned suffix, ev = scanned ++ suffix ∧ scanned.length ≤ 6 * (n+1) ∧
        scanned = scanSchedule base (reg s 0) (readWire s (4*(n+1))) ∧ P suffix t := by
    refine ⟨scanEvents base s ++ suffix, t, scanChunk pc live loaded readNow v1 away steps,
      scanEvents base s, suffix, rfl, ?_, final, res⟩
    unfold scanEvents
    split <;> simp <;> omega
  have wireStep : containsOne (readWire s (4 * (n + 1))) =
      (isMatch s || containsOne (wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0 + 4) (4*n))) := by
    rw [show 4 * (n + 1) = 4*n + 4 by omega]
    exact readWireFour s (4*n)
  cases matchWord : isMatch s with
  | true =>
    have hit : containsOne (readWire s (4 * (n + 1))) = true := by simp [wireStep, matchWord]
    obtain ⟨suffix,t,hs,hp⟩ := post next memNext connNext flagsNext linkNext spNext statusNext (scanFrame base s) (by simpa [hit] using scanResultEq base s matchWord)
    apply outEvent suffix t hs hp
    rw [schedule, matchWord, if_pos rfl, List.append_nil]
  | false =>
    have rr := scanResultRegs base s matchWord
    have cursor : reg next 0 = reg s 0 + 4 := rr.1
    have length : reg next 2 = reg s 2 - 4 := rr.2.1
    have nextNat : (reg next 2).toNat = 4 * n := by
      rw [length, BitVec.toNat_sub]
      have bound := (reg s 2).isLt
      rw [count] at bound
      change ((2^64 - 4) + (reg s 2).toNat) % 2^64 = _
      rw [count]
      omega
    have wireNext : readWire next (4*n) =
        wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0 + 4) (4*n) := by
      unfold readWire
      rw [show next.mem = s.mem from memNext, cursor]
    have hit : containsOne (readWire s (4 * (n+1))) = containsOne (readWire next (4*n)) := by
      rw [wireStep, matchWord, wireNext]
      rfl
    cases n with
    | zero =>
      have endCount : reg s 2#5 = 4#64 := BitVec.eq_of_toNat_eq (by exact count)
      have lastPC : next.pc = site base 19 := by
        have hpc := scanResultNe base s matchWord
        rw [show reg s 2 = 4 from endCount] at hpc
        exact hpc
      have noHit : containsOne (readWire s (4 * (0+1))) = false := by rw [hit]; rfl
      obtain ⟨suffix,t,hs,hp⟩ := post next memNext connNext flagsNext linkNext spNext statusNext (scanFrame base s)
        (by rw [noHit]; exact lastPC)
      apply outEvent suffix t hs hp
      rw [schedule, matchWord]
      exact (List.append_nil _).symm
    | succ n =>
      have more : reg s 2 ≠ 4#64 := by
        intro h
        have z : (reg s 2).toNat = 4 := congrArg BitVec.toNat h
        omega
      have nextPC : next.pc = site base 13 := by
        have hpc := scanResultNe base s matchWord
        rw [if_neg (show reg s 2 ≠ 4 from more)] at hpc
        exact hpc
      have canRead (k : Nat) (hk : k+4 ≤ (reg next 2).toNat) :
          next.mem.canRead (atOffset (reg next 0) k) 4 = true := by
        rw [show next.mem = s.mem from memNext, cursor]
        have same : atOffset (reg s 0 + 4) k = atOffset (reg s 0) (k+4) := by
          simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (4#64)]
        rw [same]
        apply readable
        rw [nextNat] at hk
        omega
      have postNext (last : State) (lastMem : last.mem = next.mem)
          (lastConn : reg last 1 = reg next 1) (lastFlags : reg last 4 = reg next 4)
          (lastLink : reg last 30 = reg next 30) (lastSP : last.sp = next.sp)
          (lastStatus : last.status = next.status) (lastFrame : frame next last)
          (lastPc : last.pc = site base (if containsOne (readWire next (4*(n+1))) then 32 else 19)) :
          ∃ ev t, Steps base resume last ev t ∧ P ev t := by
        apply post last (lastMem.trans memNext) (lastConn.trans connNext)
          (lastFlags.trans flagsNext) (lastLink.trans linkNext) (lastSP.trans spNext)
          (lastStatus.trans statusNext) (frameTrans (scanFrame base s) lastFrame)
        simpa only [hit] using lastPc
      obtain ⟨ev, t, steps, pref, suffix, rfl, nsteps, sched, hp⟩ :=
        scanLoop base resume next n nextNat nextPC liveNext (memNext.symm ▸ loaded)
          canRead (rr.2.2.trans v1) away postNext
      refine ⟨scanEvents base s ++ (pref ++ suffix), t, scanChunk pc live loaded readNow v1 away steps,
        scanEvents base s ++ pref, suffix, (List.append_assoc _ _ _).symm, ?_, ?_, hp⟩
      · simp [scanEvents, matchWord]
        omega
      · rw [schedule, sched, cursor, wireNext]
        simp [matchWord]
termination_by n

private def controller (s : State) : Word := s.mem.read64 (atOffset (reg s 1) roleOffset)

private def handshakeState (s : State) : Word := s.mem.read64 (atOffset (reg s 1) stateOffset)

private def flagsWord (s : State) : Word := s.mem.read64 (atOffset (reg s 1) flagsOffset)

private def countWord (s : State) : Word := s.mem.read64 (reg s 2)

private def masked (x m : Word) : PState := ⟨(x &&& m).msb, (x &&& m) == 0, false, false⟩

private def subFlags (x y : Word) : PState := (AddWithCarry64 x (~~~y) true).2

private def preState (base : Word) (s : State) (i : Nat) : State :=
  let a := if 1 ≤ i then s.writeReg64 (g 2) (countWord s) else s
  let b := if 3 ≤ i then a.setPState (masked (countWord s) 3) else a
  let c := if 5 ≤ i then b.writeReg64 (g 3) (controller s) else b
  let d := if 7 ≤ i then c.writeReg64 (g 3) (handshakeState s) else c
  let e := if 8 ≤ i then d.setPState (subFlags (handshakeState s) 1) else d
  let f := if 10 ≤ i then e.writeReg64 (g 4) (flagsWord s) else e
  let j := if 11 ≤ i then f.setPState (masked (flagsWord s) 6144) else f
  let k := if 13 ≤ i then j.writeReg64 (g 5) 0x01000000 else j
  k.setPC (site base i)

private theorem preFrame (base : Word) (s : State) (i : Nat) : frame s (preState base s i) := by
  unfold preState
  exact frameTrans (frameIf (1 ≤ i) (frameReg _ 2 _ (by decide)))
    (frameTrans (frameIf (3 ≤ i) (framePS _ _))
    (frameTrans (frameIf (5 ≤ i) (frameReg _ 3 _ (by decide)))
    (frameTrans (frameIf (7 ≤ i) (frameReg _ 3 _ (by decide)))
    (frameTrans (frameIf (8 ≤ i) (framePS _ _))
    (frameTrans (frameIf (10 ≤ i) (frameReg _ 4 _ (by decide)))
    (frameTrans (frameIf (11 ≤ i) (framePS _ _))
    (frameTrans (frameIf (13 ≤ i) (frameReg _ 5 _ (by decide))) (framePC _ _))))))))

private def preBranch (s : State) (i : Nat) : Bool :=
  match i with
  | 1 => countWord s == 0
  | 3 => (countWord s &&& 3) != 0
  | 5 => controller s != 0
  | 8 => handshakeState s != 1
  | 11 => (flagsWord s &&& 6144) != 0
  | _ => false

private def preEvent (base : Word) (s : State) (i : Nat) : Observation :=
  match i with
  | 0 => readTrace base 0 (reg s 2) 8
  | 4 => readTrace base 4 (atOffset (reg s 1) roleOffset) 8
  | 6 => readTrace base 6 (atOffset (reg s 1) stateOffset) 8
  | 9 => readTrace base 9 (atOffset (reg s 1) flagsOffset) 8
  | _ => plain base i

private theorem prefixSites (i : Nat) (hi : i < 13) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega

set_option maxHeartbeats 2000000 in
private theorem prefixStep {os : OS} {l : Quic.Put24.Contract.Load os.profile} (h : Loaded os l s)
    (i : Nat) (hi : i < 13) :
    (program l.actualEntry).evalInst (instructions[i]'(by change i < 34; omega)) (preState l.actualEntry s i) =
      if preBranch s i then (preState l.actualEntry s i).setPC (site l.actualEntry 32)
      else preState l.actualEntry s (i+1) := by
  have rd0 : s.mem.canRead (s.regs.regs 2#5) 8 = true := h.countRead
  have rd4 : s.mem.canRead (s.regs.regs 1#5 + 16#64) 8 = true := h.fieldRead roleOffset (by decide)
  have rd6 : s.mem.canRead (s.regs.regs 1#5 + 8#64) 8 = true := h.fieldRead stateOffset (by decide)
  have rd9 : s.mem.canRead (s.regs.regs 1#5 + 72#64) 8 = true := h.fieldRead flagsOffset (by decide)
  have z : (AddWithCarry64 (s.mem.read64 (s.regs.regs 1#5 + 8#64))
      18446744073709551614#64 true).2.z = (s.mem.read64 (s.regs.regs 1#5 + 8#64) == 1#64) :=
    cmpZero64 (s.mem.read64 (s.regs.regs 1#5 + 8#64)) 1#64
  rcases prefixSites i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [preState, countWord, controller, handshakeState, flagsWord, roleOffset, stateOffset,
      flagsOffset, preBranch, masked, subFlags, g, site, atOffset, instructions,
      Program.evalInst, execInstWithSvc, execLdr, execLogicalImm, evalLogical, execMoveWide, execAddSubImm, evalAddSub,
      ConditionHolds, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.setPC, State.setPState, State.advancePC, RegFile.read, RegFile.write,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      BitVec.add_assoc, rd0, rd4, rd6, rd9, z] <;>
    split <;> simp_all

private theorem prefixObserved (base : Word) (s : State) (i : Nat) (hi : i < 13) :
    observe (instructions[i]'(by change i < 34; omega)) (preState base s i) = preEvent base s i := by
  rcases prefixSites i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | simp [observe, instructions, preState, preEvent, readTrace, evalAddrMode, State.setPC, State.readReg64, g]

private def setupResult (base : Word) (s : State) (i : Nat) : State :=
  (preState base s i).setPC (site base 32)

private def setupTrace (base : Word) (s : State) (i : Nat) : List Observation :=
  if i < 13 then
    preEvent base s i :: if preBranch s i then [] else setupTrace base s (i+1)
  else []
termination_by 13 - i

private def setupFinal (base : Word) (s : State) (i : Nat) : State :=
  if i < 13 then
    if preBranch s i then setupResult base s i else setupFinal base s (i+1)
  else preState base s i
termination_by 13 - i

private theorem preStateImage (base : Word) (s : State) (i : Nat) : (preState base s i).mem = s.mem := by
  unfold preState
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> rfl

private theorem preStateLive (base : Word) (s : State) (i : Nat) : (preState base s i).status = s.status := by
  unfold preState
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> rfl

private theorem setupExec {os : OS} {l : Quic.Put24.Contract.Load os.profile} (h : Loaded os l s)
    (i : Nat) (small : i ≤ 13)
    (tail : Steps l.actualEntry (returnAddress l) (setupFinal l.actualEntry s i) tr t) :
    Steps l.actualEntry (returnAddress l) (preState l.actualEntry s i)
      (setupTrace l.actualEntry s i ++ tr) t := by
  by_cases hi : i < 13
  · rw [setupTrace.eq_1, if_pos hi, List.cons_append]
    rw [setupFinal.eq_1, if_pos hi] at tail
    rw [← prefixObserved _ _ i hi]
    let f : Fin words.length := ⟨i, by change i < 34; omega⟩
    have away := siteNotReturn h (i := i) (by omega)
    have pc : (preState l.actualEntry s i).pc = site l.actualEntry i := rfl
    have live : (preState l.actualEntry s i).status = .Running :=
      (preStateLive _ _ _).trans h.live
    have loaded : Image l.actualEntry (preState l.actualEntry s i).mem := by rw [preStateImage]; exact h.image
    have step := prefixStep h i hi
    by_cases exit : preBranch s i = true
    · simp only [exit, if_true, List.nil_append] at tail step ⊢
      exact stepAt f pc (pc ▸ away) live loaded step tail
    · have exit' : preBranch s i = false := by cases hb : preBranch s i <;> simp_all
      simp only [exit', Bool.false_eq_true, if_false] at tail step ⊢
      exact stepAt f pc (pc ▸ away) live loaded step
        (setupExec h (i+1) (by omega) tail)
  · rw [setupTrace.eq_1, if_neg hi, List.nil_append]
    rwa [setupFinal.eq_1, if_neg hi] at tail
termination_by 13 - i

theorem executeSetup {os : OS} {l : Quic.Put24.Contract.Load os.profile} (h : Loaded os l s)
    (tail : Steps l.actualEntry (returnAddress l) (setupFinal l.actualEntry s 0) tr t) :
    Steps l.actualEntry (returnAddress l) s (setupTrace l.actualEntry s 0 ++ tr) t := by
  have initial : preState l.actualEntry s 0 = s := by
    change s.setPC (site l.actualEntry 0) = s
    have pc : site l.actualEntry 0 = s.pc := by simpa [site, atOffset] using h.pc.symm
    rw [pc]
    cases s
    rfl
  simpa only [initial] using setupExec h 0 (by decide) tail

private def commitWrites (f : Word) : List (Nat × Word) :=
  [(flagsOffset, (f ||| 4) &&& ~~~512), (stateOffset, 4), (errorOffset, 0),
   (reasonOffset, 7), (ptoOffset, 0), (lossOffset, -1), (closeOffset, 0), (pingOffset, -1)]

private def commitEvent (base : Word) (s : State) (i : Nat) : Observation :=
  let destination (off : Nat) := atOffset (reg s 1) off
  let e := Quic.Put24.Contract.Event.mk .fetch (site base i) 4
  match i with
  | 21 => ⟨e, none, some (destination flagsOffset, 8)⟩
  | 23 => ⟨e, none, some (destination stateOffset, 8)⟩
  | 24 => ⟨e, none, some (destination errorOffset, 8)⟩
  | 26 => ⟨e, none, some (destination reasonOffset, 8)⟩
  | 27 => ⟨e, none, some (destination ptoOffset, 8)⟩
  | 29 => ⟨e, none, some (destination lossOffset, 8)⟩
  | 30 => ⟨e, none, some (destination closeOffset, 8)⟩
  | 31 => ⟨e, none, some (destination pingOffset, 8)⟩
  | _ => plain base i

private def writtenFields (i : Nat) : Nat :=
  if i ≤ 21 then 0 else if i ≤ 23 then 1 else if i ≤ 24 then 2
  else if i ≤ 26 then 3 else if i ≤ 27 then 4 else if i ≤ 29 then 5
  else if i ≤ 30 then 6 else if i ≤ 31 then 7 else 8

private def commitState (base : Word) (s : State) (i : Nat) : State :=
  let a := if i = 19 then s else s.writeReg64 (g 4)
    (if i = 20 then reg s 4 ||| 4 else (reg s 4 ||| 4) &&& ~~~512)
  let b := if i ≤ 22 then a else a.writeReg64 (g 3)
    (if i ≤ 25 then 4 else if i ≤ 28 then 7 else -1)
  (b.setMem (applyWrites s ((commitWrites (reg s 4)).take (writtenFields i)))).setPC (site base i)

private theorem commitFrame (base : Word) (s : State) (i : Nat) : frame s (commitState base s i) := by
  let x := if i = 19 then s else s.writeReg64 (g 4)
    (if i = 20 then reg s 4 ||| 4 else (reg s 4 ||| 4) &&& ~~~512)
  have first : frame s x := by
    unfold x
    split
    · exact frameSelf s
    · exact frameReg _ 4 _ (by decide)
  let y := if i ≤ 22 then x else x.writeReg64 (g 3)
    (if i ≤ 25 then 4 else if i ≤ 28 then 7 else -1)
  have second : frame x y := by
    unfold y
    split
    · exact frameSelf x
    · exact frameReg _ 3 _ (by decide)
  exact frameTrans first (frameTrans second (frameTrans (frameMem y _) (framePC _ _)))

private theorem commitSites (i : Nat) (lo : 19 ≤ i) (hi : i < 32) :
    i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨
    i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega

private theorem commitObserved (base : Word) (s : State) (i : Nat) (lo : 19 ≤ i) (hi : i < 32) :
    observe (instructions[i]'(by change i < 34; omega)) (commitState base s i) = commitEvent base s i := by
  rcases commitSites i lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem wordCanWrite0 (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canWrite a n = m.canWrite a n := by
  have perm8 (addr target : Word) (b : BitVec 8) : ∀ m : Memory,
      (m.write8 target b).perm addr = m.perm addr := by
    intro m
    by_cases h : addr = target
    · subst addr
      simp only [Memory.perm, Memory.write8, Memory.rawPerm]
      cases m.cells target with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission <;> rfl
    · simp [Memory.perm, Memory.rawPerm, Memory.write8, h]
  have perm64 (addr : Word) : (m.write64 p x).perm addr = m.perm addr := by
    simp only [Memory.write64, perm8]
  unfold Memory.canWrite
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, perm64, ih]

private theorem placedWrite (s : State) (ws : List (Nat × Word)) (a : Word) (n : Nat) :
    (applyWrites s ws).canWrite a n = s.mem.canWrite a n := by
  unfold applyWrites
  generalize s.mem = memory
  induction ws generalizing memory with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, wordCanWrite0]

private theorem write64Image (h : Image base m) (p x : Word)
    (nonalias : ∀ i < 8, ∀ j < 136, atOffset p i ≠ atOffset base j) :
    Image base (m.write64 p x) := by
  intro i
  obtain ⟨align, allow, word⟩ := h i
  let pc := site base i
  have apart (j : Nat) (hj : j < 4) (k : Nat) (hk : k < 8) :
      atOffset pc j ≠ atOffset p k := by
    have size : i.val < 34 := i.isLt
    have sum : atOffset pc j = atOffset base (4 * i.val + j) := by
      simp [pc, site, atOffset, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum]
    exact (nonalias k hk (4 * i.val + j) (by omega)).symm
  have cell (j : Nat) (hj : j < 4) :
      (m.write64 p x).cells (atOffset pc j) = m.cells (atOffset pc j) := by
    unfold Memory.write64
    have e0 : atOffset pc j ≠ p := by simpa [atOffset] using apart j hj 0 (by decide)
    have e1 : atOffset pc j ≠ p + 1#64 := apart j hj 1 (by decide)
    have e2 : atOffset pc j ≠ p + 2#64 := apart j hj 2 (by decide)
    have e3 : atOffset pc j ≠ p + 3#64 := apart j hj 3 (by decide)
    have e4 : atOffset pc j ≠ p + 4#64 := apart j hj 4 (by decide)
    have e5 : atOffset pc j ≠ p + 5#64 := apart j hj 5 (by decide)
    have e6 : atOffset pc j ≠ p + 6#64 := apart j hj 6 (by decide)
    have e7 : atOffset pc j ≠ p + 7#64 := apart j hj 7 (by decide)
    simp [Memory.write8, e0, e1, e2, e3, e4, e5, e6, e7]
  have cell0 : (m.write64 p x).cells pc = m.cells pc := by simpa [atOffset] using cell 0 (by decide)
  have cell1 : (m.write64 p x).cells (pc + 1#64) = m.cells (pc + 1#64) := cell 1 (by decide)
  have cell2 : (m.write64 p x).cells (pc + 2#64) = m.cells (pc + 2#64) := cell 2 (by decide)
  have cell3 : (m.write64 p x).cells (pc + 3#64) = m.cells (pc + 3#64) := cell 3 (by decide)
  change pc.toNat % 4 = 0 ∧ (m.write64 p x).canExec pc 4 = true ∧ (m.write64 p x).read32 pc = words[i.val]
  have perm : (m.write64 p x).canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [cell0, cell1, cell2, cell3]
  have bytes : (m.write64 p x).read32 pc = m.read32 pc := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [cell0, cell1, cell2, cell3]
  exact ⟨align, perm.trans allow, bytes.trans word⟩

set_option maxHeartbeats 2000000 in
private theorem commitStep (i : Nat) (lo : 19 ≤ i) (hi : i < 32)
    (writable : ∀ off ∈ (commitWrites (reg s 4)).map Prod.fst,
      s.mem.canWrite (atOffset (reg s 1) off) 8 = true) :
    (program base).evalInst (instructions[i]'(by change i < 34; omega)) (commitState base s i) =
      commitState base s (i+1) := by
  have wf : s.mem.canWrite (s.regs.regs 1#5 + 72#64) 8 = true := writable flagsOffset (by simp [commitWrites])
  have ws : s.mem.canWrite (s.regs.regs 1#5 + 8#64) 8 = true := writable stateOffset (by simp [commitWrites])
  have we : s.mem.canWrite (s.regs.regs 1#5 + 80#64) 8 = true := writable errorOffset (by simp [commitWrites])
  have wr : s.mem.canWrite (s.regs.regs 1#5 + 88#64) 8 = true := writable reasonOffset (by simp [commitWrites])
  have wt : s.mem.canWrite (s.regs.regs 1#5 + 2296#64) 8 = true := writable ptoOffset (by simp [commitWrites])
  have wl : s.mem.canWrite (s.regs.regs 1#5 + 2304#64) 8 = true := writable lossOffset (by simp [commitWrites])
  have wc : s.mem.canWrite (s.regs.regs 1#5 + 2336#64) 8 = true := writable closeOffset (by simp [commitWrites])
  have wp : s.mem.canWrite (s.regs.regs 1#5 + 2344#64) 8 = true := writable pingOffset (by simp [commitWrites])
  rcases commitSites i lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [commitState, commitWrites, writtenFields, applyWrites, atOffset, flagsOffset, stateOffset,
      errorOffset, reasonOffset, ptoOffset, lossOffset, closeOffset, pingOffset,
      instructions, Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, execMoveWide,
      execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.writeSized, State.readReg, State.readReg64, State.writeReg64, State.writeReg, State.setMem,
      State.setPC, State.advancePC, RegFile.read, RegFile.write, g, site, atOffset,
      BitVec.add_assoc, wordCanWrite0, wf, ws, we, wr, wt, wl, wc, wp] <;>
    funext r <;> by_cases first : r = 3#5 <;> by_cases second : r = 4#5 <;> simp [first, second] at *

private theorem applyWritesImage (h : Image base s.mem) (writes : List (Nat × Word))
    (nonalias : ∀ w ∈ writes, ∀ i < 8, ∀ j < 136,
      atOffset (atOffset (reg s 1) w.1) i ≠ atOffset base j) :
    Image base (applyWrites s writes) := by
  unfold applyWrites
  generalize s.mem = m at h ⊢
  induction writes generalizing m with
  | nil => exact h
  | cons w ws ih =>
    change Image base (ws.foldl _ (m.write64 (atOffset (reg s 1) w.1) w.2))
    apply ih
    · intro x hx
      exact nonalias x (List.mem_cons_of_mem w hx)
    · apply write64Image h
      exact nonalias w List.mem_cons_self

private theorem commitStateImage (h : Image base s.mem) (i : Nat)
    (nonalias : ∀ w ∈ commitWrites (reg s 4), ∀ j < 8, ∀ k < 136,
      atOffset (atOffset (reg s 1) w.1) j ≠ atOffset base k) :
    Image base (commitState base s i).mem := by
  change Image base (applyWrites s ((commitWrites (reg s 4)).take (writtenFields i)))
  apply applyWritesImage h
  intro w hw
  exact nonalias w (List.mem_of_mem_take hw)

private theorem commitStateLive (base : Word) (s : State) (i : Nat) :
    (commitState base s i).status = s.status := by
  unfold commitState
  split <;> (try split) <;> (try split) <;> rfl

private theorem commitExec (base resume : Word) (s : State) (i : Nat) (lo : 19 ≤ i) (hi : i ≤ 32)
    (h : Image base s.mem) (live : s.status = .Running)
    (away : ∀ i < 34, site base i ≠ resume)
    (writable : ∀ off ∈ (commitWrites (reg s 4)).map Prod.fst,
      s.mem.canWrite (atOffset (reg s 1) off) 8 = true)
    (nonalias : ∀ w ∈ commitWrites (reg s 4), ∀ j < 8, ∀ k < 136,
      atOffset (atOffset (reg s 1) w.1) j ≠ atOffset base k)
    (tail : Steps base resume (commitState base s 32) tr t) :
    Steps base resume (commitState base s i)
      (((List.range' i (32-i)).map (commitEvent base s)) ++ tr) t := by
  by_cases short : i < 32
  · have difference : 32 - i = (32 - (i+1)) + 1 := by omega
    have ev : List.range' i (32-i) = i :: List.range' (i+1) (32-(i+1)) := by
      calc
        List.range' i (32-i) = List.range' i (32-(i+1)+1) := congrArg (List.range' i ·) difference
        _ = _ := rfl
    rw [ev, List.map_cons, List.cons_append, ← commitObserved base s i lo short]
    let f : Fin words.length := ⟨i, by change i < 34; omega⟩
    have pc : (commitState base s i).pc = site base i := rfl
    have running := (commitStateLive base s i).trans live
    exact stepAt f pc (pc ▸ away i (by omega)) running (commitStateImage h i nonalias)
      (commitStep i lo short writable)
      (commitExec base resume s (i+1) (by omega) (by omega) h live away writable nonalias tail)
  · have atEnd : i = 32 := by omega
    subst i
    exact tail
termination_by 32 - i

theorem executeCommit (pc : s.pc = site base 19) (h : Image base s.mem) (live : s.status = .Running)
    (away : ∀ i < 34, site base i ≠ resume) (link : reg s 30 = resume)
    (writable : ∀ off ∈ (commitWrites (reg s 4)).map Prod.fst,
      s.mem.canWrite (atOffset (reg s 1) off) 8 = true)
    (nonalias : ∀ w ∈ commitWrites (reg s 4), ∀ j < 8, ∀ k < 136,
      atOffset (atOffset (reg s 1) w.1) j ≠ atOffset base k) :
    ∃ t, Steps base resume s
      ((List.range' 19 13).map (commitEvent base s) ++ [plain base 32, plain base 33]) t ∧
      reg t 0 = 0 ∧ t.pc = resume ∧ t.mem = applyWrites s (commitWrites (reg s 4)) ∧
      t.status = s.status ∧ t.sp = s.sp ∧ frame s t := by
  have link' : reg (commitState base s 32) 30 = resume := by
    simpa [commitState, State.readReg64, State.writeReg64, State.setPC, State.setMem, RegFile.read, RegFile.write, g] using link
  obtain ⟨t, steps, rstat, rpc, rmem, rst, rsp, fr⟩ := finish (s := commitState base s 32) ⟨32, by decide⟩ rfl away rfl
    (commitStateImage h 32 nonalias) live link'
  refine ⟨t, ?_, rstat, rpc, rmem, rst, rsp, frameTrans (commitFrame base s 32) fr⟩
  have start : commitState base s 19 = s := by
    change s.setPC (site base 19) = s
    rw [← pc]
    cases s
    rfl
  simpa only [start] using commitExec base resume s 19 (by decide) (by decide)
    h live away writable nonalias steps

private def proceeds (s : State) : Bool :=
  countWord s != 0 && (countWord s &&& 3) == 0 && controller s == 0 &&
    handshakeState s == 1 && (flagsWord s &&& 6144) == 0

private theorem terminalSetup (base : Word) (s : State) :
    setupFinal base s 0 =
      if countWord s = 0 then setupResult base s 1
      else if (countWord s &&& 3) ≠ 0 then setupResult base s 3
      else if controller s ≠ 0 then setupResult base s 5
      else if handshakeState s ≠ 1 then setupResult base s 8
      else if (flagsWord s &&& 6144) ≠ 0 then setupResult base s 11
      else preState base s 13 := by
  rw [setupFinal.eq_1]
  simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
  rw [setupFinal.eq_1]
  simp only [preBranch, Nat.reduceLT, if_true, beq_iff_eq, Nat.reduceAdd]
  split
  · rfl
  · rw [setupFinal.eq_1]
    simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
    rw [setupFinal.eq_1]
    simp only [preBranch, Nat.reduceLT, if_true, bne_iff_ne, Nat.reduceAdd]
    split
    · rfl
    · rw [setupFinal.eq_1]
      simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
      rw [setupFinal.eq_1]
      simp only [preBranch, Nat.reduceLT, if_true, bne_iff_ne, Nat.reduceAdd]
      split
      · rfl
      · rw [setupFinal.eq_1]
        simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
        rw [setupFinal.eq_1]
        simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
        rw [setupFinal.eq_1]
        simp only [preBranch, Nat.reduceLT, if_true, bne_iff_ne, Nat.reduceAdd]
        split
        · rfl
        · rw [setupFinal.eq_1]
          simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
          rw [setupFinal.eq_1]
          simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
          rw [setupFinal.eq_1]
          simp only [preBranch, Nat.reduceLT, if_true, bne_iff_ne, Nat.reduceAdd]
          split
          · rfl
          · rw [setupFinal.eq_1]
            simp only [preBranch, Bool.false_eq_true, if_false, Nat.reduceLT, if_true, Nat.reduceAdd]
            rw [setupFinal.eq_1]
            rfl

private theorem terminalSetupFull (base : Word) (s : State) (accept : proceeds s = true) :
    setupFinal base s 0 = preState base s 13 := by
  simp [proceeds, Bool.and_eq_true, and_assoc] at accept
  rw [terminalSetup]
  simp [accept.1, accept.2.1, accept.2.2.1, accept.2.2.2.1, accept.2.2.2.2]

private theorem setupRejected (base : Word) (s : State) (reject : proceeds s = false) :
    ∃ i, i < 13 ∧ setupFinal base s 0 = setupResult base s i := by
  rw [terminalSetup]
  split
  · exact ⟨1, by decide, rfl⟩
  · split
    · exact ⟨3, by decide, rfl⟩
    · split
      · exact ⟨5, by decide, rfl⟩
      · split
        · exact ⟨8, by decide, rfl⟩
        · split
          · exact ⟨11, by decide, rfl⟩
          · simp_all [proceeds]

private theorem traceSetupLength (base : Word) (s : State) (i : Nat) :
    (setupTrace base s i).length ≤ 13-i := by
  rw [setupTrace.eq_1]
  split
  · rename_i hi
    split
    · simp; omega
    · simp
      have bound := traceSetupLength base s (i+1)
      omega
  · simp
termination_by 13-i

private theorem wordsCount (s : State) (accept : proceeds s = true) :
    ∃ n, (countWord s).toNat = 4 * (n + 1) := by
  have hnonzero : countWord s ≠ 0#64 := by simp [proceeds] at accept; exact accept.1.1.1.1
  have hmask : (countWord s &&& 3#64) = 0#64 := by simp [proceeds] at accept; exact accept.1.1.1.2
  have nat : (countWord s).toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat hmask
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h
    rw [← Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    exact h
  have pos : 0 < (countWord s).toNat := by
    by_cases h : (countWord s).toNat = 0
    · exact (hnonzero (BitVec.eq_of_toNat_eq (show (countWord s).toNat = (0#64).toNat from h))).elim
    · omega
  exact ⟨(countWord s).toNat / 4 - 1, by omega⟩

private theorem wireBytesLength (read : Word → UInt8) (start : Word) (n : Nat) :
    (wireBytes read start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [wireBytes, ih]

private theorem proceeds_eq (l : Quic.Put24.Contract.Load p) (s : State) :
    proceeds s = (properExtent (key l s).bytes.length &&
      eligible (readConnection s.mem.read64 (reg s 1))) := by
  have ext : (key l s).bytes.length = (countWord s).toNat := wireBytesLength _ _ _
  have mask : ((countWord s &&& 3) == 0) = decide ((countWord s).toNat % 4 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    rw [← Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    exact ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq (by exact h)⟩
  have nonzero : ((countWord s) != 0) = decide ((countWord s).toNat ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    exact not_congr ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq (by exact h)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [proceeds, ext, properExtent, eligible, nonzero, mask, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]
  rfl

private theorem writeOffset (f : Word) {w : Nat × Word} (h : w ∈ commitWrites f) :
    w.1 + 8 ≤ connectionSize := by
  simp only [commitWrites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (by decide : flagsOffset + 8 ≤ connectionSize) | decide

private theorem connCodeDisjoint {os : OS} {l : Quic.Put24.Contract.Load os.profile}
    (h : Loaded os l s) (off : Nat) (bound : off + 8 ≤ connectionSize) :
    ∀ i < 8, ∀ j < 136, atOffset (atOffset (reg s 1) off) i ≠ atOffset l.actualEntry j := by
  intro i hi j hj eq
  have text : codeLength os.profile = 136 := by cases os <;> decide
  let k := key l s
  have apart := h.geometry.separate (code os.profile k) (by exact List.mem_cons_self)
  have vc : (conn k).Valid := h.geometry.valid _ (List.mem_cons_self)
  have vt : (code os.profile k).Valid := h.geometry.valid _ (by exact List.mem_cons_of_mem _ List.mem_cons_self)
  have connByte : (conn k).Contains (atOffset (atOffset (reg s 1) off) i) := by
    have a : atOffset (atOffset (reg s 1) off) i = atOffset (reg s 1) (off+i) := by
      simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]
    rw [a]
    change (reg s 1).toNat ≤ (atOffset (reg s 1) (off+i)).toNat ∧
      (atOffset (reg s 1) (off+i)).toNat < (reg s 1).toNat + connectionSize
    rw [site_no_wrap (by exact vc : (Region.mk (reg s 1) connectionSize).Valid) (by omega)]
    omega
  have codeByte : (code os.profile k).Contains (atOffset l.actualEntry j) := by
    change l.actualEntry.toNat ≤ (atOffset l.actualEntry j).toNat ∧
      (atOffset l.actualEntry j).toNat < l.actualEntry.toNat + codeLength os.profile
    rw [site_no_wrap (by exact vt : (Region.mk l.actualEntry (codeLength os.profile)).Valid) (by omega)]
    omega
  exact apart _ connByte (eq ▸ codeByte)

private theorem commitWritable {os : OS} {l : Quic.Put24.Contract.Load os.profile}
    (h : Loaded os l s) (f : Word) (off : Nat) (ho : off ∈ (commitWrites f).map Prod.fst) :
    s.mem.canWrite (atOffset (reg s 1) off) 8 = true := by
  apply h.fieldWrite off
  exact ho

private theorem preLink (base : Word) (s : State) (i : Nat) : reg (preState base s i) 30 = reg s 30 := by
  unfold preState
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> rfl

private theorem preStack (base : Word) (s : State) (i : Nat) : (preState base s i).sp = s.sp := by
  unfold preState
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> rfl

private def publicBranch (k : Public) (i : Nat) : Bool :=
  match i with
  | 1 => k.bytes.length == 0
  | 3 => k.bytes.length % 4 != 0
  | 5 => k.role != 0
  | 8 => k.state != 1
  | 11 => k.gates != 0
  | _ => false

private def publicPrelude (k : Public) (i : Nat) : Observation :=
  match i with
  | 0 => readTrace k.entry 0 k.extent 8
  | 4 => readTrace k.entry 4 (atOffset k.conn roleOffset) 8
  | 6 => readTrace k.entry 6 (atOffset k.conn stateOffset) 8
  | 9 => readTrace k.entry 9 (atOffset k.conn flagsOffset) 8
  | _ => plain k.entry i

private def publicSetup (k : Public) (i : Nat) : List Observation :=
  if i < 13 then
    publicPrelude k i :: if publicBranch k i then [] else publicSetup k (i+1)
  else []
termination_by 13-i

private def publicCommit (k : Public) (i : Nat) : Observation :=
  let p (off : Nat) := atOffset k.conn off
  let f := Quic.Put24.Contract.Event.mk .fetch (site k.entry i) 4
  match i with
  | 21 => ⟨f, none, some (p flagsOffset, 8)⟩
  | 23 => ⟨f, none, some (p stateOffset, 8)⟩
  | 24 => ⟨f, none, some (p errorOffset, 8)⟩
  | 26 => ⟨f, none, some (p reasonOffset, 8)⟩
  | 27 => ⟨f, none, some (p ptoOffset, 8)⟩
  | 29 => ⟨f, none, some (p lossOffset, 8)⟩
  | 30 => ⟨f, none, some (p closeOffset, 8)⟩
  | 31 => ⟨f, none, some (p pingOffset, 8)⟩
  | _ => plain k.entry i

private def publicTail (k : Public) (abandon : Bool) : List Observation :=
  (if abandon then (List.range' 19 13).map (publicCommit k) else []) ++
    [plain k.entry 32, plain k.entry 33]

private def accepts (k : Public) : Bool :=
  properExtent k.bytes.length && k.role == 0 && k.state == 1 && k.gates == 0

private def publicTrace (k : Public) : List Observation :=
  publicSetup k 0 ++
    (if accepts k then scanSchedule k.entry k.versions k.bytes ++ publicTail k (!containsOne k.bytes)
      else publicTail k false)

private theorem loadBranchPublic (l : Quic.Put24.Contract.Load p) (s : State) (i : Nat) (hi : i < 13) :
    preBranch s i = publicBranch (key l s) i := by
  have len : (key l s).bytes.length = (countWord s).toNat := wireBytesLength _ _ _
  rcases prefixSites i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | simp only [preBranch, publicBranch, len]
  · apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq (by exact h)⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    rw [← Nat.and_two_pow_sub_one_eq_mod (n := 2)]
    exact not_congr ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq (by exact h)⟩

private theorem setupIsPublic (l : Quic.Put24.Contract.Load p) (s : State) (i : Nat) :
    setupTrace l.actualEntry s i = publicSetup (key l s) i := by
  rw [setupTrace.eq_1, publicSetup.eq_1]
  by_cases hi : i < 13
  · have e : preEvent l.actualEntry s i = publicPrelude (key l s) i := by
      rcases prefixSites i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [if_pos hi, if_pos hi, loadBranchPublic l s i hi, e]
    split
    · rfl
    · exact congrArg (publicPrelude (key l s) i :: ·) (setupIsPublic l s (i+1))
  · rw [if_neg hi, if_neg hi]
termination_by 13-i

private theorem accepts_eq (l : Quic.Put24.Contract.Load p) (s : State) :
    accepts (key l s) = proceeds s := by
  rw [proceeds_eq l s]
  simp only [accepts, eligible, Bool.and_assoc]
  rfl

private theorem commitIsPublic (l : Quic.Put24.Contract.Load p) (s last : State)
    (h : reg last 1 = reg s 1) (i : Nat) (lo : 19 ≤ i) (hi : i < 32) :
    commitEvent l.actualEntry last i = publicCommit (key l s) i := by
  rcases commitSites i lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [commitEvent, publicCommit, key, h]

private theorem finishedMem {os : OS} {l : Quic.Put24.Contract.Load os.profile} (h : Loaded os l s)
    (last : State) (hm : last.mem = s.mem) (hc : reg last 1 = reg s 1)
    (hf : reg last 4 = flagsWord s) (hl : reg last 30 = reg s 30)
    (hp : last.sp = s.sp) (hs : last.status = s.status) (abandon : Bool)
    (pc : last.pc = site l.actualEntry (if abandon then 19 else 32)) :
    ∃ ev t, Steps l.actualEntry (returnAddress l) last ev t ∧
      ev = publicTail (key l s) abandon ∧
      ev.length ≤ 15 ∧ reg t 0 = 0 ∧ t.pc = returnAddress l ∧
      t.mem = (if abandon then applyWrites s (commitWrites (flagsWord s)) else s.mem) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ frame last t := by
  have away (i : Nat) (hi : i < 34) := siteNotReturn h hi
  have img : Image l.actualEntry last.mem := hm.symm ▸ h.image
  have run : last.status = .Running := hs.trans h.live
  have link : reg last 30 = returnAddress l := hl.trans h.link
  cases abandon with
  | false =>
    have loc : last.pc = site l.actualEntry 32 := pc
    obtain ⟨t, steps, status, ret, mem, live, stk, fr⟩ :=
      finish ⟨32, by decide⟩ loc away rfl img run link
    exact ⟨_, t, steps, rfl, by simp, status, ret, mem.trans hm, live.trans run, stk.trans hp, fr⟩
  | true =>
    have loc : last.pc = site l.actualEntry 19 := pc
    have write (o : Nat) (ho : o ∈ (commitWrites (reg last 4)).map Prod.fst) :
        last.mem.canWrite (atOffset (reg last 1) o) 8 = true := by
      rw [hm, hc]
      exact commitWritable h _ _ ho
    have apart (w : Nat × Word) (hw : w ∈ commitWrites (reg last 4)) (i : Nat) (hi : i <  (8 : Nat))
        (j : Nat) (hj : j < (136 : Nat)) :
        atOffset (atOffset (reg last 1) w.1) i ≠ atOffset l.actualEntry j := by
      rw [hc]
      exact connCodeDisjoint h _ (writeOffset _ hw) i hi j hj
    obtain ⟨t, steps, status, ret, mem, live, stk, fr⟩ := executeCommit loc img run away link write apart
    refine ⟨_, t, steps, ?_, by simp, status, ret, ?_, live.trans run, stk.trans hp, fr⟩
    · unfold publicTail
      simp only [if_true]
      congr 1
      apply List.map_congr_left
      intro i hi
      have b := List.mem_range'_1.mp hi
      exact commitIsPublic l s last hc i (by omega) (by omega)
    · rw [mem]
      simp only [applyWrites, hm, hc, hf]
      rfl

theorem functionalExecution {os : OS} {l : Quic.Put24.Contract.Load os.profile} (h : Loaded os l s) :
    ∃ ev t, Steps l.actualEntry (returnAddress l) s ev t ∧
      ev = publicTrace (key l s) ∧
      ev.length ≤ 40 + 12 * (key l s).bytes.length / 4 ∧
      reg t 0 = 0 ∧ t.pc = returnAddress l ∧
      t.mem = (machine os).expectedMemory l s ∧ t.status = .Running ∧ t.sp = s.sp ∧ frame s t := by
  let base := l.actualEntry
  let resume := returnAddress l
  let k := key l s
  let front := setupFinal base s 0
  have expected : (machine os).expectedMemory l s =
      (if abandons k.bytes (readConnection s.mem.read64 (reg s 1))
       then applyWrites s (commitWrites (flagsWord s)) else s.mem) := by
    unfold Machine.expectedMemory machine
    change applyWrites s (referenceWrites k.bytes (readConnection s.mem.read64 (reg s 1))) = _
    rw [referenceWrites_eq]
    split <;> rfl
  have go : abandons k.bytes (readConnection s.mem.read64 (reg s 1)) =
      (proceeds s && !containsOne k.bytes) := by
    simp only [abandons, proceeds_eq l s]
    rfl
  rw [expected, go]
  have bound := traceSetupLength base s 0
  have away (i : Nat) (hi : i < 34) : site base i ≠ resume := siteNotReturn h hi
  cases hp : proceeds s with
  | false =>
    obtain ⟨i, hi, loc⟩ := setupRejected base s hp
    have pc : front.pc = site base 32 := by rw [show front = setupResult base s i from loc]; rfl
    have hm : front.mem = s.mem := by
      rw [show front = setupResult base s i from loc]
      exact preStateImage base s i
    have live : front.status = .Running := by
      rw [show front = setupResult base s i from loc]
      exact (preStateLive base s i).trans h.live
    have link : reg front 30 = resume := by
      rw [show front = setupResult base s i from loc]
      exact (preLink base s i).trans h.link
    have stack : front.sp = s.sp := by
      rw [show front = setupResult base s i from loc]
      exact preStack base s i
    obtain ⟨t, steps, status, ret, mem, running, sp, fr⟩ := finish ⟨32, by decide⟩ pc away rfl
      (hm.symm ▸ h.image) live link
    have pre : frame s front := by
      rw [show front = setupResult base s i from loc]
      exact frameTrans (preFrame base s i) (framePC _ _)
    refine ⟨setupTrace base s 0 ++ _, t, executeSetup h steps, ?_, ?_, status, ret, ?_,
      running.trans live, sp.trans stack, frameTrans pre fr⟩
    · unfold publicTrace
      rw [accepts_eq, hp]
      rw [show setupTrace base s 0 = publicSetup (key l s) 0 from setupIsPublic l s 0]
      rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · exact mem.trans hm
  | true =>
    have loc : front = preState base s 13 := terminalSetupFull base s hp
    have bodyPC : front.pc = site base 13 := by rw [loc]; rfl
    have hm : front.mem = s.mem := by rw [loc]; rfl
    have conn : reg front 1 = reg s 1 := by rw [loc]; rfl
    have flags : reg front 4 = flagsWord s := by rw [loc]; rfl
    have cursor : reg front 0 = reg s 0 := by rw [loc]; rfl
    have count : reg front 2 = countWord s := by rw [loc]; rfl
    have setupLink : reg front 30 = reg s 30 := by rw [loc]; rfl
    have setupSP : front.sp = s.sp := by rw [loc]; rfl
    have setupStatus : front.status = s.status := by rw [loc]; rfl
    have one : reg front 5 = 0x01000000#64 := by rw [loc]; rfl
    obtain ⟨n, hn⟩ := wordsCount s hp
    have len : k.bytes.length = 4 * (n+1) := (wireBytesLength _ _ _).trans hn
    have wire : readWire front (4 * (n+1)) = k.bytes := by
      unfold readWire
      change _ = wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0) (countWord s).toNat
      rw [hn, hm, cursor]
    let R (ev : List Observation) (t : State) :=
      ev = publicTail k (!containsOne k.bytes) ∧ ev.length ≤ 15 ∧ reg t 0 = 0 ∧ t.pc = returnAddress l ∧
      t.mem = (if !containsOne k.bytes then applyWrites s (commitWrites (flagsWord s)) else s.mem) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ frame s t
    have suffix (last : State) (mem : last.mem = front.mem) (c : reg last 1 = reg front 1)
        (f : reg last 4 = reg front 4) (li : reg last 30 = reg front 30)
        (st : last.sp = front.sp) (sv : last.status = front.status) (fr : frame front last)
        (pc : last.pc = site base (if containsOne (readWire front (4*(n+1))) then 32 else 19)) :
        ∃ ev t, Steps base resume last ev t ∧ R ev t := by
      have target : last.pc = site base (if !containsOne k.bytes then 19 else 32) := by
        rw [wire] at pc
        cases hbit : containsOne k.bytes <;> simpa [hbit] using pc
      obtain ⟨ev, t, steps, trace, bound, status, pc, memory, live, stack, final⟩ :=
        finishedMem h last (mem.trans hm) (c.trans conn) (f.trans flags)
          (li.trans setupLink) (st.trans setupSP) (sv.trans setupStatus) _ target
      have pre : frame s front := by rw [loc]; exact preFrame base s 13
      exact ⟨ev, t, steps, trace, bound, status, pc, memory, live, stack, frameTrans pre (frameTrans fr final)⟩
    have count' : (reg front 2).toNat = 4*(n+1) := congrArg BitVec.toNat count |>.trans hn
    have read (i : Nat) (small : i+4 ≤ (reg front 2).toNat) :
        front.mem.canRead (atOffset (reg front 0) i) 4 = true := by
      rw [cursor, hm]
      exact h.wireRead i (by rw [count] at small; exact small)
    obtain ⟨ev, t, steps, scanned, tail, sc, scanLen, schedule, tailShape, tailLen, status, ret, mem, live, stack, fr⟩ :=
      scanLoop (P := R) base resume front n count' bodyPC (setupStatus.trans h.live)
        (hm.symm ▸ h.image) read one away suffix
    refine ⟨setupTrace base s 0 ++ ev, t, executeSetup h steps, ?_, ?_, status, ret, ?_, live, stack, fr⟩
    · unfold publicTrace
      rw [accepts_eq, hp, if_pos rfl, sc, schedule, wire, cursor, tailShape,
        show setupTrace base s 0 = publicSetup (key l s) 0 from setupIsPublic l s 0]
      rfl
    · change (setupTrace base s 0 ++ ev).length ≤ 40 + 12 * k.bytes.length / 4
      simp only [sc, List.length_append, len]
      change tail.length ≤ 15 at tailLen
      omega
    · simpa only [Bool.true_and] using mem

private theorem inside {r : Region} (h : r.Valid) (offset width : Nat)
    (positive : 0 < width) (bound : offset + width ≤ r.size) (kind : Quic.Put24.Contract.Access) :
    Fits r ⟨kind, atOffset r.base offset, width⟩ := by
  unfold Fits
  dsimp
  rw [site_no_wrap h (by omega)]
  omega

private theorem safeFetch (os : OS) {k : Public} (h : Geometry os.profile k)
    (i : Nat) (hi : i < 34) :
    Fits (code os.profile k) ⟨.fetch, site k.entry i, 4⟩ := by
  apply inside (h.valid _ (List.mem_cons_of_mem _ List.mem_cons_self)) (4*i) 4 (by decide)
  have length : (code os.profile k).size = 136 := by cases os <;> rfl
  omega

private theorem safePlain (os : OS) {k : Public} (h : Geometry os.profile k) (i : Nat) (hi : i < 34) :
    Safe os.profile k (plain k.entry i) :=
  ⟨rfl, (by change 0 < 4; decide), safeFetch os h i hi, by simp [plain], by simp [plain]⟩

private theorem safeRead (os : OS) {k : Public} (h : Geometry os.profile k) (i : Nat) (hi : i < 34)
    (addr : Word) (n : Nat)
    (loan : Fits (versionsRegion k) ⟨.read, addr, n⟩ ∨ Fits (conn k) ⟨.read, addr, n⟩ ∨
      Fits (extent k) ⟨.read, addr, n⟩) :
    Safe os.profile k (readTrace k.entry i addr n) := by
  refine ⟨rfl, (by change 0 < 4; decide), safeFetch os h i hi, ?_, by simp [readTrace]⟩
  intro a w hit
  simp only [readTrace, Option.some.injEq, Prod.mk.injEq] at hit
  rcases hit with ⟨rfl, rfl⟩
  exact loan.elim Or.inl fun b => Or.inr (b.elim Or.inl (fun c => Or.inr (Or.inl c)))

private theorem safeConn (os : OS) {k : Public} (h : Geometry os.profile k) (off : Nat)
    (hf : off + 8 ≤ connectionSize) (kind : Quic.Put24.Contract.Access) :
    Fits (conn k) ⟨kind, atOffset k.conn off, 8⟩ :=
  inside (h.valid _ List.mem_cons_self) off 8 (by decide) hf kind

private theorem safePrelude (os : OS) {k : Public} (h : Geometry os.profile k) (i : Nat) (hi : i < 13) :
    Safe os.profile k (publicPrelude k i) := by
  rcases prefixSites i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact safePlain os h _ (by decide) | skip
  · apply safeRead os h 0 (by decide)
    exact Or.inr (Or.inr (by simp [Fits, extent]))
  · exact safeRead os h 4 (by decide) _ _ (Or.inr (Or.inl (safeConn os h roleOffset (by decide) .read)))
  · exact safeRead os h 6 (by decide) _ _ (Or.inr (Or.inl (safeConn os h stateOffset (by decide) .read)))
  · exact safeRead os h 9 (by decide) _ _ (Or.inr (Or.inl (safeConn os h flagsOffset (by decide) .read)))

private theorem safePublicSetup (os : OS) {k : Public} (h : Geometry os.profile k) (i : Nat) :
    ∀ e ∈ publicSetup k i, Safe os.profile k e := by
  intro e he
  rw [publicSetup.eq_1] at he
  by_cases hi : i < 13
  · rw [if_pos hi, List.mem_cons] at he
    rcases he with rfl | ht
    · exact safePrelude os h i hi
    · split at ht
      · contradiction
      · exact safePublicSetup os h (i+1) _ ht
  · simp [hi] at he
termination_by 13-i

private theorem safeWrite (os : OS) {k : Public} (h : Geometry os.profile k) (i off : Nat)
    (hi : i < 34) (ho : off + 8 ≤ connectionSize) :
    Safe os.profile k ⟨⟨.fetch, site k.entry i, 4⟩, none, some (atOffset k.conn off, 8)⟩ := by
  refine ⟨rfl, (by change 0 < 4; decide), safeFetch os h i hi, by simp, ?_⟩
  intro a w hit
  simp only [Option.some.injEq, Prod.mk.injEq] at hit
  rcases hit with ⟨rfl, rfl⟩
  exact safeConn os h _ ho .write

private theorem safePublicCommit (os : OS) {k : Public} (h : Geometry os.profile k) (i : Nat)
    (lo : 19 ≤ i) (hi : i < 32) : Safe os.profile k (publicCommit k i) := by
  rcases commitSites i lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact safePlain os h _ (by decide) | exact safeWrite os h _ _ (by decide) (by decide)

private theorem safePublicTail (os : OS) {k : Public} (h : Geometry os.profile k) (b : Bool) :
    ∀ e ∈ publicTail k b, Safe os.profile k e := by
  intro e he
  unfold publicTail at he
  rcases List.mem_append.mp he with hc | ht
  · cases b
    · contradiction
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have bound := List.mem_range'_1.mp hi
      exact safePublicCommit os h i (by omega) (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact safePlain os h 32 (by decide)
    · exact safePlain os h 33 (by decide)

private theorem safeScanSchedule (os : OS) {k : Public} (h : Geometry os.profile k)
    (wire : List UInt8) (off : Nat) (fit : off + wire.length ≤ k.bytes.length) :
    ∀ e ∈ scanSchedule k.entry (atOffset k.versions off) wire, Safe os.profile k e := by
  match wire with
  | [] | [_] | [_,_] | [_,_,_] => simp [scanSchedule]
  | a :: b :: c :: d :: rest =>
    intro e he
    rw [scanSchedule.eq_1, List.mem_append] at he
    rcases he with here | later
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl | rfl
      · apply safeRead os h 13 (by decide)
        left
        have valid : (versionsRegion k).Valid := h.valid _ (by
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        apply inside valid off 4 (by decide)
        change off + 4 ≤ k.bytes.length
        simp only [List.length_cons] at fit
        omega
      · exact safePlain os h 14 (by decide)
      · exact safePlain os h 15 (by decide)
    · split at later
      · contradiction
      · rcases List.mem_append.mp later with control | recursed
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at control
          rcases control with rfl | rfl | rfl
          · exact safePlain os h 16 (by decide)
          · exact safePlain os h 17 (by decide)
          · exact safePlain os h 18 (by decide)
        · have addr : atOffset k.versions off + 4#64 = atOffset k.versions (off+4) := by
            simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]
          rw [show atOffset k.versions off + 4 = atOffset k.versions (off+4) from addr] at recursed
          have bound : off + 4 + rest.length ≤ k.bytes.length := by
            simp only [List.length_cons] at fit
            omega
          exact safeScanSchedule os h rest (off+4) bound e recursed
termination_by wire.length

private theorem safePublic (os : OS) {k : Public} (h : Geometry os.profile k) :
    ∀ e ∈ publicTrace k, Safe os.profile k e := by
  intro e he
  unfold publicTrace at he
  rcases List.mem_append.mp he with hs | rest
  · exact safePublicSetup os h 0 _ hs
  · split at rest
    · rcases List.mem_append.mp rest with hs | ht
      · have zero : atOffset k.versions 0 = k.versions := by simp [atOffset]
        have hx : e ∈ scanSchedule k.entry (atOffset k.versions 0) k.bytes := by rw [zero]; exact hs
        exact safeScanSchedule os h k.bytes 0 (by simp) e hx
      · exact safePublicTail os h _ e ht
    · exact safePublicTail os h _ e rest

private theorem allResults {os : OS} {l : Quic.Put24.Contract.Load os.profile} (h : Loaded os l s)
    (run : Steps l.actualEntry (returnAddress l) s ev t) :
    ev = publicTrace (key l s) ∧ ev.length ≤ 40 + 12 * (key l s).bytes.length / 4 ∧
      reg t 0 = 0 ∧ t.pc = returnAddress l ∧ t.mem = (machine os).expectedMemory l s ∧
      t.status = .Running ∧ t.sp = s.sp ∧ frame s t := by
  obtain ⟨_, _, checked, result⟩ := functionalExecution h
  obtain ⟨rfl, rfl⟩ := deterministic run checked
  exact result

private theorem checkedBaseline (os : OS) : Baseline.Equal (machine os).Requirements := by
  let m := machine os
  have status : m.Results fun _ _ _ t => reg t 0 = 0 :=
    fun _ _ _ _ h run => (allResults h run).2.2.1
  have refStatus : m.Results fun l s _ t => m.status t = (reference (m.key l s).bytes
      (readConnection (m.read s) (m.key l s).conn)).1 := status
  have capacity : m.Results fun _ _ _ t => m.status t ≠ 1 := by
    intro l s trace t h run
    have zero := status l s trace t h run
    change reg t 0 ≠ 1
    rw [zero]
    decide
  have output : m.Results fun l s _ t => m.initialMemory t = m.expectedMemory l s :=
    fun _ _ _ _ h run => (allResults h run).2.2.2.2.1
  have rollback : m.Results fun _ s _ t => m.status t ≠ 0 → m.initialMemory t = m.initialMemory s :=
    fun l s ev t h run fail => (fail (status l s ev t h run)).elim
  have commits : m.Results fun l s _ t => m.status t = 0 ∧ m.initialMemory t = m.expectedMemory l s :=
    fun l s ev t h run => ⟨status l s ev t h run, output l s ev t h run⟩
  have safe : (m.Results fun l s ev _ => ∀ e ∈ ev, Safe os.profile (m.key l s) e) ∧
      (∀ l s, m.entry l s → Geometry os.profile (m.key l s) ∧ ∃ outside, Borrowed os.profile (m.key l s) outside) := by
    constructor
    · intro l s ev t h run
      rw [(allResults h run).1]
      exact safePublic os h.geometry
    · intro l s h
      exact ⟨h.geometry, h.loan⟩
  have abi : m.Results fun l s _ t => m.returned l s t := by
    intro l s ev t h run
    obtain ⟨_, _, _, pc, _, live, sp, fr⟩ := allResults h run
    exact ⟨pc, sp, live, fr⟩
  have loading : Quic.Put24.Contract.LoadPreserved os.profile := by
    intro l
    rw [l.callIdentity, l.entryIdentity, BitVec.add_assoc, BitVec.add_comm l.slide _, ← BitVec.add_assoc, l.linkedTarget]
  have bound : (∀ l s, m.entry l s → ∃ tr t, m.run l s tr t) ∧
      m.Results (fun l s tr _ => tr.length ≤ 40 + 12 * (m.key l s).bytes.length / 4) := by
    constructor
    · intro l s h
      obtain ⟨tr,t,run,_⟩ := functionalExecution h
      exact ⟨tr,t,run⟩
    · exact fun _ _ _ _ h run => (allResults h run).2.1
  have same : m.Pairs Eq := by
    intro l s ev t l' s' ev' t' h h' run run' obs
    exact (allResults h run).1.trans ((congrArg publicTrace obs).trans (allResults h' run').1.symm)
  have timing (cost : Observation → Nat) : m.Pairs fun x y => (x.map cost).sum = (y.map cost).sum :=
    fun l s tr t l' s' tr' t' h h' run run' obs =>
      congrArg (fun xs => (xs.map cost).sum) (same l s tr t l' s' tr' t' h h' run run' obs)
  have interaction : m.Results fun _ _ ev _ => m.normalEvents ev :=
    fun _ _ _ _ _ run => ordinary run
  exact ⟨refStatus, capacity, output, output, rollback, commits, safe, ⟨safe, interaction⟩,
    ⟨bound, interaction⟩, interaction, interaction, interaction, interaction, interaction,
    ⟨loading, abi⟩, ⟨safe, interaction⟩, interaction, bound, ⟨bound, interaction⟩,
    commits, same, same, timing, commits, timing, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

theorem linux_equal : LinuxEqual := checkedBaseline .linux

theorem macos_equal : MacosEqual := checkedBaseline .macos

theorem windows_equal : WindowsEqual := checkedBaseline .windows

end Quic.OnVN.ARM64
