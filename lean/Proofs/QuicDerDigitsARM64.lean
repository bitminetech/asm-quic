import Expected.QuicDerDigitsARM64Baseline
import Proofs.QuicDerDigitsArithmetic
import Proofs.QuicDerDigitsBaseline

set_option maxHeartbeats 1200000

namespace Quic.DerDigits.ARM64
open Arm64
open Quic.Baseline (Address)

theorem decodeImage : words.map decode = instructions.map some := by decide +kernel

theorem fetchImage (base : Address) (m : Memory) (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (site base i.val) = some (instructions[i.val]'(by exact i.isLt)) := by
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

theorem join {base s t u head tail}
    (first : Executes base head s t) (suffix : Executes base tail t u) :
    Executes base (head ++ tail) s u := by
  induction first with
  | stop => exact suffix
  | next live loaded _ ih => exact .next live loaded (ih suffix)

private theorem stepAt (base : Address) (s t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = site base i.val)
    (exec : one base i s = t) (obs : observe (instructions[i.val]'(by exact i.isLt)) s = e) :
    Executes base [e] s t := by
  have f := fetchImage base s.mem loaded i
  rw [← pc] at f
  rw [← obs, ← exec]
  exact .next running f (.stop _)

private theorem pcAdvance (base : Address) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site address
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem add64 (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private theorem sub64 (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private def flags (w : Word) := (AddWithCarry64 w (~~~9#64) true).2

private theorem high (w : Word) : ConditionHolds .HI (flags w) = decide (9 < w.toNat) := by
  have hw := w.isLt
  let sum := 1#65 + ((~~~9#64).setWidth 65 + w.setWidth 65)
  have sumNat : sum.toNat = 2^64 - 9 + w.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  have carry : sum.msb = decide (9 ≤ w.toNat) := by
    rw [BitVec.msb_eq_decide, sumNat]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  have zero : ((AddWithCarry64 w (~~~9#64) true).1 == 0) = decide (w.toNat = 9) := by
    rw [sub64]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      simp [BitVec.toNat_sub] at h'
      omega
    · intro h
      have hw9 : w = 9#64 := BitVec.eq_of_toNat_eq h
      simp [hw9]
  change (sum.msb && !((AddWithCarry64 w (~~~9#64) true).1 == 0)) = _
  rw [carry, zero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem advanceEntry (base : Address) (s : State)
    (pc : s.pc = base) (img : HasImage base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (count s) 8 = true) :
    Executes base [readAt base 0 (count s) 8, event base 4] s
      (((s.writeReg64 .x1 (s.mem.read64 (count s))).writeReg64 .x3 0).setPC (site base 2)) := by
  let a := (s.writeReg64 .x1 (s.mem.read64 (count s))).setPC (site base 1)
  have aEq : one base ⟨0, by decide⟩ s = a := by
    have read' : s.mem.canRead (s.readReg64 .x1) 8 = true := read
    simp [one, instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, a, site, address,
      read', count]
  have bEq : one base ⟨1, by decide⟩ a =
      (((s.writeReg64 .x1 (s.mem.read64 (count s))).writeReg64 .x3 0).setPC (site base 2)) := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, a, State.advancePC,
      State.writeReg, State.writeReg64, State.setPC, pcAdvance]
  exact join (stepAt base s a ⟨0, by decide⟩ img live (by simpa [site, address] using pc) aEq
      (by simp [observe, instructions, evalAddrMode, pc, readAt, event, address, count]))
    (stepAt base a _ ⟨1, by decide⟩ img live rfl bEq rfl)

private theorem loopTest (base : Address) (s : State)
    (pc : s.pc = site base 2) (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base [event base 8] s
      (s.setPC (site base (if count s = 0 then 12 else 3))) := by
  have a : site base 2 + 40#64 = site base 12 := by
    change base + 8#64 + 40#64 = base + 48#64
    bv_omega
  apply stepAt base s _ ⟨2, by decide⟩ img live pc
  · unfold count
    by_cases h : s.readReg64 .x1 = 0#64 <;>
      simp [one, instructions, Program.evalInst, execInstWithSvc, State.readReg,
        State.advancePC, State.setPC, pc, a, h, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private def cursor (s : State) := s.readReg64 .x0
private def scratch (s : State) := s.readReg64 .x4

private def parsed (base : Address) (s : State) : State :=
  let w := digitWord (s.mem.read8 (cursor s))
  ((((s.writeReg64 .x0 (cursor s + 1)).writeReg64 .x4 w).setPState (flags w)).setPC
    (site base (if 9 < w.toNat then 11 else 7)))

private theorem loopReadDigit (base : Address) (s : State)
    (pc : s.pc = site base 3) (img : HasImage base s.mem) (live : s.status = .Running)
    (read : s.mem.canRead (cursor s) 1 = true) :
    Executes base (readAt base 12 (cursor s) 1 :: sites base [16, 20, 24]) s (parsed base s) := by
  let b := (s.mem.read8 (cursor s)).zeroExtend 64
  let a := ((s.writeReg64 .x0 (cursor s + 1)).writeReg64 .x4 b).setPC (site base 4)
  let d := ((s.writeReg64 .x0 (cursor s + 1)).writeReg64 .x4 (b - 48)).setPC (site base 5)
  let e := (d.setPState (flags (b - 48))).setPC (site base 6)
  have ea : one base ⟨3, by decide⟩ s = a := by
    have read' : s.mem.canRead (s.readReg64 .x0) 1 = true := read
    simp [one, instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, pc, a,
      pcAdvance, read', b, cursor]
  have ed : one base ⟨4, by decide⟩ a = d := by
    have sub (x : Word) : (AddWithCarry64 x 18446744073709551567#64 true).1 = x - 48 :=
      sub64 x 48
    simp [one, instructions, Program.evalInst, execInstWithSvc, evalAddSub, sub,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, a, d, pcAdvance]
    funext i
    split <;> simp_all
  have ee : one base ⟨5, by decide⟩ d = e := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, evalAddSub, flags,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      State.advancePC, State.setPC, State.setPState, d, e, pcAdvance]
  have jump : site base 6 + 20#64 = site base 11 := by
    change base + 24#64 + 20#64 = base + 44#64
    bv_omega
  have finish : one base ⟨6, by decide⟩ e = parsed base s := by
    change (if ConditionHolds .HI (flags (b - 48)) then e.setPC (site base 6 + 20#64) else
      e.advancePC) = _
    rw [high, jump]
    have bEq : b = (s.mem.read8 (cursor s)).zeroExtend 64 := rfl
    by_cases test : 9 < (b - 48).toNat
    · rw [decide_eq_true_eq.mpr test, if_pos rfl]
      simp only [parsed, digitWord, ← bEq, if_pos test]
      rfl
    · rw [decide_eq_false_iff_not.mpr test]
      simp only [Bool.false_eq_true, if_false, parsed, digitWord, ← bEq, if_neg test]
      change e.setPC (site base 6 + 4#64) = _
      rw [pcAdvance]
      rfl
  exact join (stepAt base s a ⟨3, by decide⟩ img live pc ea
      (by simp [observe, instructions, evalAddrMode, pc, site, readAt, event, cursor]))
    (join (stepAt base a d ⟨4, by decide⟩ img live rfl ed rfl)
      (join (stepAt base d e ⟨5, by decide⟩ img live rfl ee rfl)
        (stepAt base e _ ⟨6, by decide⟩ img live rfl finish rfl)))

private def continued (base : Address) (s : State) : State :=
  (((s.writeReg64 .x3 (accum s * 10 + scratch s)).writeReg64 .x1 (count s - 1)).setPC
    (site base 2))

private theorem loopAdvance (base : Address) (s : State)
    (pc : s.pc = site base 7) (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base (sites base [28, 32, 36, 40]) s (continued base s) := by
  let a := (s.writeReg64 .x3 (accum s + accum s * 4)).setPC (site base 8)
  let d := (s.writeReg64 .x3 (accum s * 10 + scratch s)).setPC (site base 9)
  let e := (d.writeReg64 .x1 (count s - 1)).setPC (site base 10)
  have shift4 (x : Word) : shiftVal .W64 x .LSL 2 = x * 4 := by
    change x <<< 2 = x * 4
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  have shift2 (x : Word) : shiftVal .W64 x .LSL 1 = x * 2 := by
    change x <<< 1 = x * 2
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  have ea : one base ⟨7, by decide⟩ s = a := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, State.readReg, State.writeReg,
      State.advancePC, State.writeReg64, State.setPC, evalAddSub, add64, shift4, a, accum, pc, pcAdvance]
  have ed : one base ⟨8, by decide⟩ a = d := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, State.readReg, State.readReg64,
      State.writeReg, State.advancePC, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
      evalAddSub, add64, shift2, a, d, accum, scratch, pcAdvance]
    funext i
    by_cases h : i = 3#5 <;> simp [h]
    exact doubleFive _ _
  have ee : one base ⟨9, by decide⟩ d = e := by
    have sub (x : Word) : (AddWithCarry64 x 18446744073709551614#64 true).1 = x - 1 := sub64 x 1
    simp [one, instructions, Program.evalInst, execInstWithSvc, State.readReg, State.readReg64,
      State.writeReg, State.advancePC, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
      evalAddSub, sub, d, e, count, pcAdvance]
  have jump : site base 10 + (-32#64) = site base 2 := by
    change base + 40#64 + (-32#64) = base + 8#64
    bv_omega
  have finish : one base ⟨10, by decide⟩ e = continued base s := by
    change e.setPC (site base 10 + (-32#64)) = _
    rw [jump]
    rfl
  exact join (stepAt base s a ⟨7, by decide⟩ img live pc ea
      (by simp [observe, instructions, pc, site, event]))
    (join (stepAt base a d ⟨8, by decide⟩ img live rfl ed rfl)
      (join (stepAt base d e ⟨9, by decide⟩ img live rfl ee rfl)
        (stepAt base e _ ⟨10, by decide⟩ img live rfl finish rfl)))

private theorem badDigit (base : Address) (s : State)
    (pc : s.pc = site base 11) (img : HasImage base s.mem) (live : s.status = .Running) :
    Executes base [event base 44] s ((s.writeReg64 .x3 (-1)).setPC (site base 12)) := by
  apply stepAt base s _ ⟨11, by decide⟩ img live pc
  · simp [one, instructions, Program.evalInst, execInstWithSvc, State.writeReg,
      State.advancePC, State.writeReg64, State.setPC, pc, pcAdvance]
  · simp [observe, instructions, pc, site, event]

private theorem frameTrans {s t u : State} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  constructor
  · intro i a b c d
    exact (tu.1 i a b c d).trans (st.1 i a b c d)
  · have h := congrArg (fun t : State =>
      {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) tu.2
    exact h.trans st.2

private theorem loop (base : Address) (s : State) (bytes : List UInt8) (n : Nat)
    (pc : s.pc = site base 2) (img : HasImage base s.mem) (live : s.status = .Running)
    (len : (count s).toNat = bytes.length) (val : accum s = BitVec.ofNat 64 n)
    (contents : bytes = slice s.mem.read8 (cursor s) bytes.length)
    (read : ∀ i, i < bytes.length → s.mem.canRead (address (cursor s) i) 1 = true) :
    ∃ t, Executes base (loopTrace base (cursor s) bytes) s t ∧
      t.pc = site base 12 ∧ t.mem = s.mem ∧ t.status = .Running ∧
      accum t = encode (parse n bytes) ∧ Frame s t := by
  induction bytes generalizing s n with
  | nil =>
    have zero : count s = 0 := BitVec.eq_of_toNat_eq len
    let t := s.setPC (site base 12)
    refine ⟨t, ?_, rfl, rfl, live, val, ?_⟩
    · simpa [loopTrace, sites, zero, t] using loopTest base s pc img live
    · exact ⟨fun _ _ _ _ _ => rfl, rfl⟩
  | cons b bs ih =>
    have split : b = UInt8.ofNat (s.mem.read8 (cursor s)).toNat ∧
        bs = slice s.mem.read8 (cursor s + 1) bs.length := by
      simpa only [List.length_cons, slice, List.cons.injEq] using contents
    have bNat : b.toNat = (s.mem.read8 (cursor s)).toNat := by
      rw [split.1]
      simp
    have nonzero : count s ≠ 0#64 := by
      intro zero
      rw [zero] at len
      simp at len
    let a := s.setPC (site base 3)
    let d := parsed base a
    have start : Executes base [event base 8] s a := by simpa [nonzero, a] using loopTest base s pc img live
    have read0 : a.mem.canRead (cursor a) 1 = true := by
      simpa [address] using read 0 (by simp)
    have loadedDigit := loopReadDigit base a rfl img live read0
    have scan : Executes base (bodyTrace base (cursor s)) s d := join start loadedDigit
    have same : Frame s d := by
      refine ⟨?_, rfl⟩
      intro i z o th f
      simp [d, parsed, a, State.writeReg64, RegFile.read, RegFile.write,
        State.setPC, State.setPState, z, f]
    have big : (9 < (digitWord (s.mem.read8 (cursor s))).toNat) ↔
        ¬(48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
      rw [bNat, ← digit_test]
      omega
    by_cases valid : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · have small : ¬9 < (digitWord (s.mem.read8 (cursor s))).toNat := fun h => big.mp h valid
      have dpc : d.pc = site base 7 := by
        change site base (if 9 < (digitWord (s.mem.read8 (cursor s))).toNat then 11 else 7) = _
        rw [if_neg small]
      let e := continued base d
      have de := loopAdvance base d dpc img live
      have bounded : bs.length < 2^64 := by have h := (count s).isLt; simp at len; omega
      have nextLen : (count e).toNat = bs.length := by
        change (count s - 1#64).toNat = bs.length
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        simp only [List.length_cons] at len
        rw [len]
        omega
      have nextVal : accum e = BitVec.ofNat 64 (n * 10 + (b.toNat - 48)) := by
        change accum s * 10 + digitWord (s.mem.read8 (cursor s)) = _
        rw [val, bNat]
        exact decimal_step _ _ (bNat ▸ valid.1)
      have nextRead (i : Nat) (hi : i < bs.length) : e.mem.canRead (address (cursor e) i) 1 = true := by
        change s.mem.canRead (address (cursor s + 1) i) 1 = true
        have addr : address (cursor s + 1) i = address (cursor s) (1 + i) := by
          simp [address, BitVec.ofNat_add, BitVec.add_assoc]
        rw [addr]
        exact read (1+i) (by simp; omega)
      obtain ⟨t, run, done, mem, running, result, frame⟩ :=
        ih e _ rfl img live nextLen nextVal split.2 nextRead
      have deFrame : Frame d e := by
        refine ⟨?_, rfl⟩
        intro i z o th f
        simp [e, continued, State.writeReg64, RegFile.read, RegFile.write,
          State.setPC, o, th]
      refine ⟨t, ?_, done, mem, running, ?_, frameTrans same (frameTrans deFrame frame)⟩
      · simpa only [loopTrace, if_pos valid, List.append_assoc] using join scan (join de run)
      · simpa only [parse, if_pos valid] using result
    · have large : 9 < (digitWord (s.mem.read8 (cursor s))).toNat := big.mpr valid
      have dpc : d.pc = site base 11 := by
        change site base (if 9 < (digitWord (s.mem.read8 (cursor s))).toNat then 11 else 7) = _
        rw [if_pos large]
      let e := (d.writeReg64 .x3 (-1)).setPC (site base 12)
      have deFrame : Frame d e := by
        refine ⟨?_, rfl⟩
        intro i z o th f
        simp [e, State.writeReg64, RegFile.read, RegFile.write, State.setPC, th]
      refine ⟨e, ?_, rfl, rfl, live, ?_, frameTrans same deFrame⟩
      · simpa only [loopTrace, if_neg valid, sites, List.map_cons, List.map_nil] using
          join scan (badDigit base d dpc img live)
      · simp [parse, valid, e, accum, State.readReg64, State.writeReg64, State.setPC, RegFile.read,
          RegFile.write, encode]


private theorem storeOther (m : Memory) (p a : Address) (v : Word)
    (apart : ∀ i, i < 8 → a ≠ address p i) : (m.write64 p v).cells a = m.cells a := by
  have a0 : a ≠ p + 0#64 := apart 0 (by decide)
  have a1 : a ≠ p + 1#64 := apart 1 (by decide)
  have a2 : a ≠ p + 2#64 := apart 2 (by decide)
  have a3 : a ≠ p + 3#64 := apart 3 (by decide)
  have a4 : a ≠ p + 4#64 := apart 4 (by decide)
  have a5 : a ≠ p + 5#64 := apart 5 (by decide)
  have a6 : a ≠ p + 6#64 := apart 6 (by decide)
  have a7 : a ≠ p + 7#64 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, if_neg a0, if_neg a1, if_neg a2,
    if_neg a3, if_neg a4, if_neg a5, if_neg a6, if_neg a7]

private theorem permWrite8 (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases e : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, e]
    | some cell =>
      obtain ⟨perms, byte⟩ := cell
      cases perms <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, e, Perm.rwx]
  · simp [Memory.perm, Memory.write8, h]

private theorem permWrite (m : Memory) (p a : Address) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permWrite8]

private theorem storeRead (m : Memory) (p : Address) (v : Word) :
    (m.write64 p v).read64 p = v := by
  have atByte {m : Memory} {p : Address} {v : BitVec 8} :
      (m.write8 p v).read8 p = v := by
    simp [Memory.write8, Memory.read8]
  have other {m : Memory} {p a : Address} {v : BitVec 8} (apart : a ≠ p) :
      (m.write8 p v).read8 a = m.read8 a := by
    simp [Memory.write8, Memory.read8, apart]
  have apart (i j : BitVec 64) (h : i ≠ j) : p + i ≠ p + j := by
    intro a
    exact h (by bv_omega)
  simp only [Memory.read64, Memory.write64]
  repeat first
    | rw [atByte]
    | rw [other (apart _ _ (by decide))]
  bv_decide

private theorem inside (p : Address) (extent i : Nat)
    (valid : (region p extent).Valid) (hi : i < extent) :
    (region p extent).Contains (address p i) := by
  change p.toNat + extent ≤ 2^64 at valid
  change p.toNat ≤ (address p i).toNat ∧ (address p i).toNat < p.toNat + extent
  unfold address
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + i < 2^64 by omega), hi]

private theorem preserveImage (base p : Address) (m : Memory) (v : Word)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 60 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 15 := j.isLt
    have addr : address pc k = address base (4*j.val+k) := by
      simp [pc, site, address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact apart i hi _ (by omega)
  have cell (k : Nat) (hk : k < 4) :
      (m.write64 p v).cells (address pc k) = m.cells (address pc k) :=
    storeOther m p _ v fun i hi => distinct k hk i hi
  have read (k : Nat) (hk : k < 4) :
      (m.write64 p v).read8 (address pc k) = m.read8 (address pc k) := by
    unfold Memory.read8
    rw [cell k hk]
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, Memory.allPerm, permWrite] using exec
  · rw [← word]
    change (m.write64 p v).read32 pc = m.read32 pc
    unfold Memory.read32
    have r0 : (m.write64 p v).read8 (pc + 0#64) = m.read8 (pc + 0#64) := read 0 (by decide)
    have r1 : (m.write64 p v).read8 (pc + 1#64) = m.read8 (pc + 1#64) := read 1 (by decide)
    have r2 : (m.write64 p v).read8 (pc + 2#64) = m.read8 (pc + 2#64) := read 2 (by decide)
    have r3 : (m.write64 p v).read8 (pc + 3#64) = m.read8 (pc + 3#64) := read 3 (by decide)
    simp only [r0, r1, r2, r3]

private def finished (s : State) : State :=
  ((s.setMem (s.mem.write64 (output s) (accum s))).writeReg64 .x0 0).setPC (s.readReg64 .lr)

private theorem finish (base : Address) (s : State)
    (pc : s.pc = site base 12) (img : HasImage base s.mem) (live : s.status = .Running)
    (writable : s.mem.canWrite (output s) 8 = true)
    (apart : ∀ i, i < 8 → ∀ j, j < 60 → address base j ≠ address (output s) i) :
    Executes base [writeAt base 48 (output s) 8, event base 52, event base 56] s
      (finished s) ∧ Frame s (finished s) := by
  let a := (s.setMem (s.mem.write64 (output s) (accum s))).setPC (site base 13)
  let b := (a.writeReg64 .x0 0).setPC (site base 14)
  have ea : one base ⟨12, by decide⟩ s = a := by
    have write : s.mem.canWrite (s.readReg64 .x2) 8 = true := writable
    simp [one, instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, write, a, State.advancePC, State.setMem,
      State.setPC, pc, pcAdvance, output, accum]
  have eb : one base ⟨13, by decide⟩ a = b := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, a, b, State.writeReg,
      State.advancePC, State.writeReg64, State.setPC, State.setMem, pcAdvance]
  have er : one base ⟨14, by decide⟩ b = finished s := by
    simp [one, instructions, Program.evalInst, execInstWithSvc, finished, a, b, State.setMem, State.setPC,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have image' : HasImage base a.mem := preserveImage base (output s) s.mem (accum s) img apart
  refine ⟨join (stepAt base s a ⟨12, by decide⟩ img live pc ea ?_) (join
    (stepAt base a b ⟨13, by decide⟩ image' live rfl eb rfl)
    (stepAt base b _ ⟨14, by decide⟩ image' live rfl er rfl)), ?_⟩
  · simp [observe, instructions, evalAddrMode, pc, site, writeAt, event, output]
  · refine ⟨?_, rfl⟩
    intro i z o th f
    simp [finished, State.setMem, State.setPC, State.writeReg64, RegFile.read, RegFile.write, z]


open Quic.Put24.Contract (Load)

private theorem bytesLength (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [slice, ih]

private theorem spanStep (p : Address) (i : Nat) :
    address p i + 1 = address p (i+1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem loopBound (base p : Address) (bytes : List UInt8) :
    (loopTrace base p bytes).length ≤ 9 * bytes.length + 1 := by
  induction bytes generalizing p with
  | nil => simp [loopTrace, sites]
  | cons b bs ih =>
    by_cases valid : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · have step := ih (p + 1#64)
      simp [loopTrace, valid, bodyTrace, sites]
      omega
    · simp [loopTrace, valid, bodyTrace, sites]
      omega

private def Safe (os : OS) (p : Public) (e : Access) : Prop :=
  (region p.entry 60).Contains e.pc ∧ AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
    e.pc ∈ ordinary p.entry

private theorem safeEvent (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (hi : i < 15) (r w : Option (Address × Nat))
    (rd : AllowsRead os.profile p r) (wr : AllowsWrite p w) :
    Safe os p (event p.entry (4*i) r w) :=
  ⟨inside p.entry 60 _ (by cases os <;> exact g.codeValid) (by omega),
    rd, wr, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

private theorem safeSites (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (offsets : List Nat) (bounded : ∀ n ∈ offsets, ∃ i, i < 15 ∧ n = 4*i) :
    ∀ e ∈ sites p.entry offsets, Safe os p e := by
  intro e member
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, hi, rfl⟩ := bounded n hn
  exact safeEvent os p g i hi none none trivial trivial

private theorem safeLoop (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (bytes : List UInt8) (fits : i + bytes.length ≤ p.bytes.length) :
    ∀ e ∈ loopTrace p.entry (address p.span i) bytes, Safe os p e := by
  induction bytes generalizing i with
  | nil =>
    apply safeSites os p g [8]
    intro n hn
    simp at hn
    exact ⟨2, by decide, hn⟩
  | cons b bs ih =>
    intro e he
    rw [loopTrace] at he
    rcases List.mem_append.mp he with first | following
    · simp only [bodyTrace, List.mem_cons] at first
      rcases first with rfl | rfl | rest
      · exact safeEvent os p g 2 (by decide) none none trivial trivial
      · apply safeEvent os p g 3 (by decide) _ none ?_ trivial
        apply Or.inr
        apply Or.inl
        have h := inside p.span p.bytes.length i g.spanValid (by simp at fits; omega)
        have hi := h.2
        change (address p.span i).toNat < p.span.toNat + p.bytes.length at hi
        exact ⟨h.1, by change (address p.span i).toNat + 1 ≤ p.span.toNat + p.bytes.length; omega⟩
      · apply safeSites os p g [16, 20, 24] _ e rest
        intro n hn
        simp at hn
        rcases hn with rfl | rfl | rfl
        · exact ⟨4, by decide, rfl⟩
        · exact ⟨5, by decide, rfl⟩
        · exact ⟨6, by decide, rfl⟩
    · by_cases valid : 48 ≤ b.toNat ∧ b.toNat ≤ 57
      · rw [if_pos valid] at following
        rcases List.mem_append.mp following with steps | tail
        · apply safeSites os p g [28, 32, 36, 40] _ e steps
          intro n hn
          simp at hn
          rcases hn with rfl | rfl | rfl | rfl
          · exact ⟨7, by decide, rfl⟩
          · exact ⟨8, by decide, rfl⟩
          · exact ⟨9, by decide, rfl⟩
          · exact ⟨10, by decide, rfl⟩
        · rw [spanStep] at tail
          exact ih (i+1) (by simp at fits; omega) e tail
      · rw [if_neg valid] at following
        apply safeSites os p g [44] _ e following
        intro n hn
        simp at hn
        exact ⟨11, by decide, hn⟩

private theorem invariantTrace (os : OS) (p : Public) (g : EntryGeometry os.profile p) :
    ∀ e ∈ trace p, Safe os p e := by
  intro e member
  simp only [trace, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | middle | rfl | rfl | rfl
  · apply safeEvent os p g 0 (by decide) _ none ?_ trivial
    exact Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact safeEvent os p g 1 (by decide) none none trivial trivial
  · exact safeLoop os p g 0 p.bytes (by omega) e (by simpa [address] using middle)
  · exact safeEvent os p g 12 (by decide) none _ trivial ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact safeEvent os p g 13 (by decide) none none trivial trivial
  · exact safeEvent os p g 14 (by decide) none none trivial trivial

private theorem observePC (i : Instr) (s : State) : (observe i s).pc = s.pc := by
  cases i <;> rfl

private theorem uniqueReturn {base ret : Address} {s t u : State} {events other : List Access}
    (one : Executes base events s t)
    (two : Executes base other s u)
    (onePC : t.pc = ret) (twoPC : u.pc = ret)
    (oneEarly : ∀ e ∈ events, e.pc ≠ ret) (twoEarly : ∀ e ∈ other, e.pc ≠ ret) :
    t = u ∧ events = other := by
  induction one generalizing other u with
  | stop =>
    cases two with
    | stop => exact ⟨rfl, rfl⟩
    | next =>
      have never := twoEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans onePC))
  | next live loaded path ih =>
    cases two with
    | stop =>
      have never := oneEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans twoPC))
    | next live' loaded' trail =>
      have same := Option.some.inj (loaded.symm.trans loaded')
      cases same
      obtain ⟨out, traceEq⟩ := ih trail onePC twoPC
        (fun e he => oneEarly e (List.mem_cons_of_mem _ he))
        (fun e he => twoEarly e (List.mem_cons_of_mem _ he))
      exact ⟨out, congrArg (List.cons _) traceEq⟩

private theorem modelExec (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      input t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (output s) (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  let a := ((s.writeReg64 .x1 (s.mem.read64 (count s))).writeReg64 .x3 0).setPC (site base 2)
  have start := advanceEntry base s h.pc h.image h.live h.countReadable
  have aLength : (count a).toNat = p.bytes.length := by
    change (s.mem.read64 (count s)).toNat = _
    exact (bytesLength s.mem.read8 (input s) (s.mem.read64 (count s)).toNat).symm
  have aContents : p.bytes = slice a.mem.read8 (cursor a) p.bytes.length := by
    rw [← aLength]
    rfl
  have aRead (i : Nat) (hi : i < p.bytes.length) :
      a.mem.canRead (address (cursor a) i) 1 = true :=
    h.spanReadable i (by change i < (count a).toNat; rwa [aLength])
  obtain ⟨u, ran, pc, mem, live, value, frame⟩ :=
    loop base a p.bytes 0 rfl h.image h.live aLength rfl aContents aRead
  have initFrame : Frame s a := by
    refine ⟨?_, rfl⟩
    intro i z o th f
    simp [a, State.writeReg64, State.setPC, RegFile.read, RegFile.write, o, th]
  have before := frameTrans initFrame frame
  have outEq : output u = output s := before.1 2 (by decide) (by decide) (by decide) (by decide)
  have linkEq : u.readReg64 .lr = s.readReg64 .lr :=
    before.1 30 (by decide) (by decide) (by decide) (by decide)
  have write : u.mem.canWrite (output u) 8 = true := by
    rw [mem, outEq]
    exact h.outputWritable
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 60) :
      address base j ≠ address (output u) i := by
    rw [outEq]
    intro same
    have outIn := inside p.output 8 i h.geometry.outputValid hi
    have codeIn := inside p.entry 60 j (by cases os <;> exact h.geometry.codeValid) hj
    change address p.entry j = address p.output i at same
    exact h.geometry.separatedImage _ outIn (by rw [← same]; cases os <;> exact codeIn)
  have hImage : HasImage base u.mem := by rw [mem]; exact h.image
  obtain ⟨ending, finalFrame⟩ := finish base u pc hImage live write apart
  let t := finished u
  have tPC : t.pc = callReturn l := linkEq.trans h.link
  have finalRun : Executes base (trace p) s t := by
    rw [outEq] at ending
    simpa only [trace, List.append_assoc] using join start (join ran ending)
  refine ⟨t, ⟨finalRun, tPC, ?_⟩, rfl, live, frameTrans before finalFrame, ?_⟩
  · intro e member eq
    apply h.returnOutside
    rw [← eq]
    exact (invariantTrace os p h.geometry e member).1
  · change u.mem.write64 (output u) (accum u) = _
    rw [outEq, mem, value, reference_correct p.bytes]
    rfl

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : State) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      input t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (output s) (reference (key (os := os) l s).bytes).2 ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.1
    change t.mem.read64 p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read8 a = s.mem.read8 a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a
    rw [mem]
    refine ⟨storeRead _ _ _, ?_, fun a => permWrite _ _ a _⟩
    intro a outside
    unfold Memory.read8
    rw [storeOther]
    intro i hi eq
    exact outside (eq ▸ inside p.output 8 i h.geometry.outputValid hi)
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := invariantTrace os (key (os := os) l s) h.geometry e member
    exact ⟨by cases os <;> exact code, read, write⟩
  · intro l s t h run
    have r := result l s t _ h run
    exact ⟨run.2.1, r.2.1, r.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      have bound := loopBound l.actualEntry (input s) (key (os := os) l s).bytes
      change (trace (key (os := os) l s)).length ≤ _
      simp only [trace, List.length_append, List.length_cons, List.length_nil]
      change 2 + ((loopTrace _ _ _).length + 3) ≤ 9 * _ + 6
      change 2 + ((loopTrace l.actualEntry (input s) (key (os := os) l s).bytes).length + 3) ≤
        9 * (key (os := os) l s).bytes.length + 6
      omega
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    have pc := (invariantTrace os (key (os := os) l s) h.geometry e member).2.2.2
    change (if e.pc ∈ ordinary l.actualEntry then none else some _) = none
    exact if_pos (show e.pc ∈ ordinary l.actualEntry from pc)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.DerDigits.ARM64
