import Expected.QuicDerDigitsX86_64Baseline
import Proofs.QuicDerDigitsArithmetic
import Proofs.QuicDerDigitsBaseline

set_option maxHeartbeats 1800000

namespace Quic.DerDigits.X86_64
open X86
open Quic.Baseline (Address)

private def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 54 :=
  (by decide : ∀ j : Fin encodings.length, offset j < 54) i

private theorem tableBound (i : Fin encodings.length) :
    offset i + width (offset i) ≤ image.length :=
  (by decide : ∀ j : Fin encodings.length, offset j + width (offset j) ≤ image.length) i

private theorem tableDecoded (i : Fin encodings.length) :
    decode ((List.range (width (offset i))).map (fun j => image[offset i + j]!)) = some (inst i) :=
  (by decide : ∀ j : Fin encodings.length,
    decode ((List.range (width (offset j))).map (fun k => image[offset j + k]!)) = some (inst j)) i

private theorem fetchImage (base : Address) (s : Cpu) (i : Fin encodings.length)
    (img : HasImage base s.mem) (pc : s.rip = address base (offset i)) :
    fetch base s = some (inst i) := by
  have ptr : s.rip - base = BitVec.ofNat 64 (offset i) := by
    rw [pc]
    unfold address
    bv_omega
  unfold fetch
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := offsetFits i; omega)]
  have same : (List.range (width (offset i))).map
      (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (List.range (width (offset i))).map (fun j => image[offset i + j]!) := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    rw [pc]
    have sum : address (address base (offset i)) j = address base (offset i + j) := by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum, img _ (by omega)]
  dsimp only
  rw [same]
  exact tableDecoded i

private theorem join {base s t u head tail}
    (first : Executes base head s t) (second : Executes base tail t u) :
    Executes base (head ++ tail) s u := by
  induction first with
  | stop => exact second
  | next live fetched _ ih => exact .next live fetched (ih second)

private theorem atSite (base : Address) (s t : Cpu) (i : Fin encodings.length)
    (img : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = address base (offset i))
    (executed : step (inst i) s = t) (seen : observe (inst i) s = e) :
    Executes base [e] s t := by
  rw [← executed, ← seen]
  exact .next live (fetchImage base s i img pc) (.stop _)

private theorem assurePC (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem qMask (a : Word) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem cmpHigh (a : Word) (f : Flags) :
    Cc.a.eval (Flags.sub .q a 9 f) = decide (9 < a.toNat) := by
  have qtrunc (a : Word) : Value.trunc .q a = a := qMask a
  simp only [Cc.eval, Flags.sub, Flags.subResult, Flags.subCF, Flags.fromResult, Value.uval,
    Value.isZero, qtrunc]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, beq_eq_false_iff_ne]
  have notSame : a - 9#64 ≠ 0#64 ↔ a.toNat ≠ 9 := by
    constructor
    · intro neq h
      have w : a = 9#64 := BitVec.eq_of_toNat_eq h
      exact neq (by simp [w])
    · intro neq h
      have w : a = 9#64 := by bv_omega
      exact neq (congrArg BitVec.toNat w)
  change (¬a.toNat < 9) ∧ a - 9#64 ≠ 0#64 ↔ 9 < a.toNat
  rw [notSame]
  omega

private def atPC (s : Cpu) (base : Address) (i : Nat) := {s with rip := address base i}

private def initialized (base : Address) (s : Cpu) : Cpu :=
  let u := s.undefBit.2
  let r := {s.regs with rsi := extent s, rax := 0}
  atPC {u with regs := r, flags := Flags.logic .d 0 s.undefBit.1 s.flags} base 5

private theorem enter (base : Address) (s : Cpu)
    (pc : s.rip = base) (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [readAt base 0 s.regs.rsi 8, event base 3] s (initialized base s) := by
  let a := atPC {s with regs := {s.regs with rsi := extent s}} base 3
  have ea : step (inst ⟨0, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
      Value.writeView, extent, Regs.get, Regs.set, atPC, pc, address, a]
  have eb : step (inst ⟨1, by decide⟩) a = initialized base s := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView,
      atPC, a, assurePC, initialized, Cpu.undefBit]
  exact join (atSite base s a ⟨0, by decide⟩ img live (by simpa [offset, offsets, address] using pc) ea
      (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event, address]))
    (atSite base a _ ⟨1, by decide⟩ img live rfl eb rfl)

private def testFlags (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rsi s.undefBit.1 s.flags}

private def tested (base : Address) (s : Cpu) : Cpu :=
  atPC (testFlags s) base (if s.regs.rsi = 0#64 then 48 else 10)

private theorem testCount (base : Address) (s : Cpu)
    (pc : s.rip = address base 5) (img : HasImage base s.mem) (live : s.ms = none)
    (canonicalDst : canonical (address base 48) = true) :
    Executes base (sites base [5, 8]) s (tested base s) := by
  let a := atPC (testFlags s) base 8
  have ea : step (inst ⟨2, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, Regs.get,
      a, atPC, pc, assurePC, testFlags, Cpu.undefBit, qMask]
  have dst : address base 8 + 2#64 + 38#64 = address base 48 := by
    unfold address
    bv_omega
  have eb : step (inst ⟨3, by decide⟩) a = tested base s := by
    by_cases h : s.regs.rsi = 0#64 <;>
      simp [inst, encodings, step, Cpu.stopped, live, a, atPC, tested, Cpu.setRip, Op.lockIllegal,
        Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, Cc.eval, Cpu.setRipChecked,
        h, assurePC, testFlags, Cpu.undefBit, canonicalDst, qMask]
  exact join (atSite base s a ⟨2, by decide⟩ img live pc ea (by simp [observe, pc, event, inst, encodings]))
    (atSite base a _ ⟨3, by decide⟩ img live rfl eb rfl)


private def parsed (base : Address) (s : Cpu) : Cpu :=
  let b := (s.mem.read s.regs.rdi).zeroExtend 64
  let d := digitWord (s.mem.read s.regs.rdi)
  let f := Flags.sub .q d 9 (Flags.sub .q b 48 s.flags)
  atPC {s with regs := {s.regs with rcx := d}, flags := f} base
    (if 9 < d.toNat then 41 else 23)

private theorem readDigit (base : Address) (s : Cpu)
    (pc : s.rip = address base 10) (img : HasImage base s.mem) (live : s.ms = none)
    (jumpCanonical : canonical (address base 41) = true) :
    Executes base (readAt base 10 s.regs.rdi 1 :: sites base [13, 17, 21]) s (parsed base s) := by
  let b := (s.mem.read s.regs.rdi).zeroExtend 64
  let d := digitWord (s.mem.read s.regs.rdi)
  let a := atPC {s with regs := {s.regs with rcx := b}} base 13
  let c := atPC {s with regs := {s.regs with rcx := d}, flags := Flags.sub .q b 48 s.flags} base 17
  let e := atPC {c with flags := Flags.sub .q d 9 c.flags} base 21
  have ea : step (inst ⟨4, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
      Cpu.readMem, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView, Value.trunc,
      Size.mask, Regs.get, Regs.set, assurePC, atPC, pc, a, b, Mem.readSize, Mem.readN]
    congr 1
    have byte (v : BitVec 8) :
        (Value.zext .b (v.setWidth 64) &&& 4294967295#64) = v.setWidth 64 := by
      unfold Value.zext Value.trunc Size.mask
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
      have hv := v.isLt
      rw [Nat.mod_eq_of_lt (show v.toNat < 2^64 by omega)]
      change v.toNat &&& (2^8 - 1) &&& (2^32 - 1) = v.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show v.toNat < 2^32 by omega)]
    exact byte _
  have ec : step (inst ⟨5, by decide⟩) a = c := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip,
      Value.trunc, Size.mask, Regs.get, Regs.set, Value.writeView, qMask, Flags.subResult,
      b, d, digitWord, a, c, atPC, assurePC]
  have ee : step (inst ⟨6, by decide⟩) c = e := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      Regs.get, qMask, b, d, c, e, atPC, assurePC]
  have dst : address base 21 + 2#64 + 18#64 = address base 41 := by
    unfold address
    bv_omega
  have efin : step (inst ⟨7, by decide⟩) e = parsed base s := by
    have branch :
        (if Cc.a.eval e.flags then e.setRipChecked (address base 21 + 2#64 + 18#64)
         else e.setRip (address base 21 + 2#64)) = parsed base s := by
      change (if Cc.a.eval (Flags.sub .q d 9 c.flags) then
        e.setRipChecked (address base 21 + 2#64 + 18#64) else
        e.setRip (address base 21 + 2#64)) = _
      rw [cmpHigh, dst]
      have dEq : d = digitWord (s.mem.read s.regs.rdi) := rfl
      by_cases h : 9 < d.toNat <;> simp [h, jumpCanonical, Cpu.setRipChecked, Cpu.setRip,
        parsed, ← dEq, atPC, e, c, b, assurePC]
    have running : e.ms = none := live
    have location : e.rip = address base 21 := rfl
    simpa [inst, encodings, step, Cpu.stopped, running, location, Op.lockIllegal] using branch
  exact join (atSite base s a ⟨4, by decide⟩ img live pc ea
      (by simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, readAt, event]))
    (join (atSite base a c ⟨5, by decide⟩ img live rfl ec rfl)
      (join (atSite base c e ⟨6, by decide⟩ img live rfl ee rfl)
        (atSite base e _ ⟨7, by decide⟩ img live rfl efin rfl)))

private def continued (base : Address) (s : Cpu) : Cpu :=
  let flags := Flags.sub .q s.regs.rsi 1 (Flags.add .q s.regs.rdi 1 s.flags)
  let regs := {s.regs with rax := s.regs.rax * 10 + s.regs.rcx, rdi := s.regs.rdi + 1, rsi := s.regs.rsi - 1}
  atPC {s with regs := regs, flags := flags} base 5

private theorem more (base : Address) (s : Cpu)
    (pc : s.rip = address base 23) (img : HasImage base s.mem) (live : s.ms = none)
    (jumpCanonical : canonical (address base 5) = true) :
    Executes base (sites base [23, 27, 31, 35, 39]) s (continued base s) := by
  let a := atPC {s with regs := {s.regs with rax := s.regs.rax + s.regs.rax * 4}} base 27
  let b := atPC {s with regs := {s.regs with rax := s.regs.rax * 10 + s.regs.rcx}} base 31
  let c := atPC {b with
    regs := {b.regs with rdi := s.regs.rdi + 1}
    flags := Flags.add .q s.regs.rdi 1 s.flags} base 35
  let d := atPC {c with
    regs := {c.regs with rsi := s.regs.rsi - 1}
    flags := Flags.sub .q s.regs.rsi 1 c.flags} base 39
  have ea : step (inst ⟨8, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip,
      Value.writeView, Regs.get, Regs.set, Scale.toVal, pc, atPC, a, assurePC]
  have eb : step (inst ⟨9, by decide⟩) a = b := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Cpu.setReg, Cpu.setRip,
      Value.writeView, Regs.get, Regs.set, Scale.toVal, atPC, a, b, assurePC]
    exact doubleFive _ _
  have ec : step (inst ⟨10, by decide⟩) b = c := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip,
      Value.trunc, Size.mask, Regs.get, Regs.set, Value.writeView, qMask, Flags.addResult,
      b, c, atPC, assurePC]
  have ed : step (inst ⟨11, by decide⟩) c = d := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip,
      Value.trunc, Size.mask, Regs.get, Regs.set, Value.writeView, qMask, Flags.subResult,
      b, c, d, atPC, assurePC]
  have dst : address base 39 + 2#64 + 18446744073709551580#64 = address base 5 := by
    unfold address
    bv_omega
  have efin : step (inst ⟨12, by decide⟩) d = continued base s := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked,
      atPC, b, c, d, continued, dst, jumpCanonical]
  exact join (atSite base s a ⟨8, by decide⟩ img live pc ea
      (by simp [observe, inst, encodings, pc, event]))
    (join (atSite base a b ⟨9, by decide⟩ img live rfl eb rfl)
      (join (atSite base b c ⟨10, by decide⟩ img live rfl ec rfl)
        (join (atSite base c d ⟨11, by decide⟩ img live rfl ed rfl)
          (atSite base d _ ⟨12, by decide⟩ img live rfl efin rfl))))

private theorem bad (base : Address) (s : Cpu)
    (pc : s.rip = address base 41) (img : HasImage base s.mem) (live : s.ms = none) :
    Executes base [event base 41] s (atPC {s with regs := {s.regs with rax := -1}} base 48) := by
  apply atSite base s _ ⟨13, by decide⟩ img live pc
  · simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.setReg, Cpu.writeOperand, Cpu.setRip, Value.trunc, Size.mask,
      Regs.set, Value.writeView, atPC, pc, assurePC]
  · simp [observe, inst, encodings, pc, event]


private theorem frameTrans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r a b c d e => (tu.1 r a b c d e).trans (st.1 r a b c d e),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have h := congrArg (fun t : Cpu =>
      {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) tu.2.2.2
  exact h.trans st.2.2.2

private theorem frameTest (base : Address) (s : Cpu) : Frame s (tested base s) := by
  exact ⟨fun _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩

private theorem frameParsed (base : Address) (s : Cpu) : Frame s (parsed base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r a b c d e
  cases r <;> first | rfl | contradiction

private theorem frameContinued (base : Address) (s : Cpu) : Frame s (continued base s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r a b c d e
  cases r <;> first | rfl | contradiction

private theorem loop (base : Address) (s : Cpu) (bytes : List UInt8) (n : Nat)
    (pc : s.rip = address base 5) (img : HasImage base s.mem) (live : s.ms = none)
    (canonicalPc : ∀ i, i ∈ offsets → canonical (address base i) = true)
    (len : s.regs.rsi.toNat = bytes.length) (val : s.regs.rax = BitVec.ofNat 64 n)
    (contents : bytes = slice s.mem.read s.regs.rdi bytes.length) :
    ∃ t, Executes base (loopTrace base s.regs.rdi bytes) s t ∧
      t.rip = address base 48 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rax = encode (parse n bytes) ∧ Frame s t ∧ t.regs.rsp = s.regs.rsp := by
  induction bytes generalizing s n with
  | nil =>
    let a := tested base s
    have test := testCount base s pc img live (canonicalPc 48 (by decide))
    have zero : s.regs.rsi = 0#64 := BitVec.eq_of_toNat_eq len
    refine ⟨a, test, ?_, rfl, live, val, frameTest base s, rfl⟩
    simp [a, tested, zero, atPC]
  | cons b bs ih =>
    let a := tested base s
    have test := testCount base s pc img live (canonicalPc 48 (by decide))
    have nonzero : s.regs.rsi ≠ 0#64 := by
      intro h
      simp [h] at len
    have apc : a.rip = address base 10 := by simp [a, tested, nonzero, atPC]
    have split : b = UInt8.ofNat (s.mem.read s.regs.rdi).toNat ∧
        bs = slice s.mem.read (s.regs.rdi + 1) bs.length := by
      simpa only [List.length_cons, slice, List.cons.injEq] using contents
    have bNat : b.toNat = (s.mem.read s.regs.rdi).toNat := by rw [split.1]; simp
    let d := parsed base a
    have scan : Executes base (bodyTrace base s.regs.rdi) s d :=
      join test (readDigit base a apc img live (canonicalPc 41 (by decide)))
    have big : (9 < (digitWord (s.mem.read s.regs.rdi)).toNat) ↔
        ¬(48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
      rw [bNat, ← digit_test]
      omega
    have frame : Frame s d := frameTrans (frameTest base s) (frameParsed base a)
    by_cases valid : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · have small : ¬9 < (digitWord (s.mem.read s.regs.rdi)).toNat := fun h => big.mp h valid
      have dpc : d.rip = address base 23 := by
        change address base (if 9 < (digitWord (s.mem.read s.regs.rdi)).toNat then 41 else 23) = _
        rw [if_neg small]
      let e := continued base d
      have de := more base d dpc img live (canonicalPc 5 (by decide))
      have bounded : bs.length < 2^64 := by have h := s.regs.rsi.isLt; simp at len; omega
      have nextLen : e.regs.rsi.toNat = bs.length := by
        change (s.regs.rsi - 1#64).toNat = bs.length
        rw [BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        simp only [List.length_cons] at len
        rw [len]
        omega
      have nextVal : e.regs.rax = BitVec.ofNat 64 (n * 10 + (b.toNat - 48)) := by
        change s.regs.rax * 10 + digitWord (s.mem.read s.regs.rdi) = _
        rw [val, bNat]
        exact decimal_step _ _ (bNat ▸ valid.1)
      obtain ⟨t, run, done, mem, running, result, following, sp⟩ :=
        ih e _ rfl img live nextLen nextVal split.2
      refine ⟨t, ?_, done, mem, running, ?_, frameTrans frame
        (frameTrans (frameContinued base d) following), sp⟩
      · simpa only [loopTrace, if_pos valid, List.append_assoc] using join scan (join de run)
      · simpa only [parse, if_pos valid] using result
    · have large : 9 < (digitWord (s.mem.read s.regs.rdi)).toNat := big.mpr valid
      have dpc : d.rip = address base 41 := by
        change address base (if 9 < (digitWord (s.mem.read s.regs.rdi)).toNat then 41 else 23) = _
        rw [if_pos large]
      let e := atPC {d with regs := {d.regs with rax := -1}} base 48
      have deFrame : Frame d e := by
        refine ⟨?_, rfl, rfl, rfl⟩
        intro r a b c d e
        cases r <;> first | rfl | contradiction
      refine ⟨e, ?_, rfl, rfl, live, ?_, frameTrans frame deFrame, rfl⟩
      · simpa only [loopTrace, if_neg valid, sites, List.map_cons, List.map_nil] using
          join scan (bad base d dpc img live)
      · change (-1 : Word) = encode (parse n (b :: bs))
        rw [parse, if_neg valid]
        rfl

private theorem memoryOther (m : Mem) (p q v : Word) (n : Nat)
    (apart : ∀ i, i < n → q ≠ address p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [address] using apart 0 (by omega)
    · intro i hi
      have eq : address (p + 1) i = address p (i+1) := by
        simp [address, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [eq]
      exact apart (i+1) (by omega)

private theorem keepImage (base p v : Address) (m : Mem)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 54 → address base j ≠ address p i) :
    HasImage base (m.writeSize .q p v) := by
  intro j hj
  unfold Mem.writeSize
  rw [memoryOther, img j hj]
  intro i hi
  exact apart i hi j hj

private def finished (s : Cpu) (ret : Address) : Cpu :=
  let r := { s.regs with rax := 0, rsp := s.regs.rsp + 8 }
  {s.undefBit.2 with
    regs := r
    rip := ret
    flags := Flags.logic .d 0 s.undefBit.1 s.flags
    mem := s.mem.writeSize .q s.regs.rdx s.regs.rax}

private theorem finish (base : Address) (s : Cpu) (ret : Address)
    (pc : s.rip = address base 48) (img : HasImage base s.mem) (live : s.ms = none)
    (canonicalReturn : canonical ret = true) (returnWord : s.mem.readSize .q s.regs.rsp = ret)
    (apart : ∀ i, i < 8 → ∀ j, j < 54 → address base j ≠ address s.regs.rdx i)
    (stackApart : ∀ i, i < 8 → ∀ j, j < 8 → address s.regs.rsp j ≠ address s.regs.rdx i) :
    Executes base [writeAt base 48 s.regs.rdx 8, event base 51, readAt base 53 s.regs.rsp 8] s
      (finished s ret) ∧ Frame s (finished s ret) := by
  let m := s.mem.writeSize .q s.regs.rdx s.regs.rax
  let a := atPC {s with mem := m} base 51
  let b := atPC {a.undefBit.2 with
    regs := {a.regs with rax := 0}
    flags := Flags.logic .d 0 a.undefBit.1 a.flags} base 53
  have ea : step (inst ⟨14, by decide⟩) s = a := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset,
      Value.trunc, Size.mask, Regs.get, qMask, a, m, atPC, pc, assurePC]
  have eb : step (inst ⟨15, by decide⟩) a = b := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, atPC, a, b, assurePC, Cpu.undefBit]
  have stack : m.readSize .q s.regs.rsp = ret := by
    rw [← returnWord]
    apply Mem.readN_congr
    intro j hj
    apply memoryOther
    intro i hi
    exact stackApart i hi j hj
  have er : step (inst ⟨16, by decide⟩) b = finished s ret := by
    simp [inst, encodings, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
      Regs.get, Regs.set, Value.writeView, b, a, finished, atPC, Cpu.undefBit, stack, canonicalReturn]
    rfl
  have img' : HasImage base m := keepImage base s.regs.rdx s.regs.rax s.mem img apart
  refine ⟨join (atSite base s a ⟨14, by decide⟩ img live pc ea ?_)
    (join (atSite base a b ⟨15, by decide⟩ img' live rfl eb rfl)
      (atSite base b _ ⟨16, by decide⟩ img' live rfl er rfl)), ?_⟩
  · simp [observe, inst, encodings, Ea.addr, Ea.offset, Regs.get, pc, writeAt, event]
  · refine ⟨?_, rfl, rfl, rfl⟩
    intro r a b c d e
    cases r <;> first | rfl | contradiction

/- The following memory round-trip proof is adapted from x86lean X86/Effects.lean
at pinned x86lean commit 2a32a6e; its original author credits vir's
VIRBridge/Mem.lean (Apache-2.0). -/

/-- A store of `n` bytes at `a` leaves every byte outside its span as it was. -/
private theorem roundtrip_writeN_frame (m : Mem) (a b v : BitVec 64) : ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) →
    (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [roundtrip_writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

/-- Inside its span (`n ≤ 8`), a store of `n` bytes reads back byte `k` of the value at `a + k`. -/
private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [roundtrip_writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
private theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]


open Quic.Put24.Contract (Load)

private theorem bytesLength (read : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice read p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [slice, ih]

private theorem inside (p : Address) (extent i : Nat)
    (valid : (region p extent).Valid) (hi : i < extent) :
    (region p extent).Contains (address p i) := by
  change p.toNat + extent ≤ 2^64 at valid
  change p.toNat ≤ (address p i).toNat ∧ (address p i).toNat < p.toNat + extent
  unfold address
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + i < 2^64 by omega), hi]

private theorem observePC (i : Instr) (s : Cpu) : (observe i s).pc = s.rip := by
  unfold observe
  split <;> rfl

private theorem uniqueReturn {base ret : Address} {s t u : Cpu} {events other : List Access}
    (one : Executes base events s t) (two : Executes base other s u)
    (onePC : t.rip = ret) (twoPC : u.rip = ret)
    (oneEarly : ∀ e ∈ events, e.pc ≠ ret) (twoEarly : ∀ e ∈ other, e.pc ≠ ret) :
    t = u ∧ events = other := by
  induction one generalizing other u with
  | stop =>
    cases two with
    | stop => exact ⟨rfl, rfl⟩
    | next =>
      have never := twoEarly _ List.mem_cons_self
      exact False.elim (never ((observePC _ _).trans onePC))
  | next live loaded path ih =>
    cases two with
    | stop =>
      have never := oneEarly _ List.mem_cons_self
      exact False.elim (never ((observePC _ _).trans twoPC))
    | next live' loaded' trail =>
      have same := Option.some.inj (loaded.symm.trans loaded')
      cases same
      obtain ⟨out, traceEq⟩ := ih trail onePC twoPC
        (fun e he => oneEarly e (List.mem_cons_of_mem _ he))
        (fun e he => twoEarly e (List.mem_cons_of_mem _ he))
      exact ⟨out, congrArg (List.cons _) traceEq⟩

private theorem spanStep (p : Address) (i : Nat) :
    address p i + 1 = address p (i+1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem loopBound (base p : Address) (bytes : List UInt8) :
    (loopTrace base p bytes).length ≤ 11 * bytes.length + 2 := by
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
  (region p.entry 54).Contains e.pc ∧ AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
    e.pc ∈ ordinary p.entry

private theorem safeEvent (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (hi : i ∈ offsets) (r w : Option (Address × Nat))
    (rd : AllowsRead os.profile p r) (wr : AllowsWrite p w) :
    Safe os p (event p.entry i r w) := by
  have bound : ∀ j ∈ offsets, j < 54 := by
    intro j hj
    simp [offsets] at hj
    omega
  exact ⟨inside p.entry 54 i (by cases os <;> exact g.codeValid) (bound i hi),
    rd, wr, List.mem_map.mpr ⟨i, hi, rfl⟩⟩

private theorem safeSites (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (indices : List Nat) (included : ∀ n ∈ indices, n ∈ offsets) :
    ∀ e ∈ sites p.entry indices, Safe os p e := by
  intro e member
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp member
  exact safeEvent os p g n (included n hn) none none trivial trivial

private theorem safeLoop (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (bytes : List UInt8) (fits : i + bytes.length ≤ p.bytes.length) :
    ∀ e ∈ loopTrace p.entry (address p.span i) bytes, Safe os p e := by
  induction bytes generalizing i with
  | nil =>
    apply safeSites os p g [5, 8]
    intro n hn
    simp at hn
    rcases hn with rfl | rfl <;> decide
  | cons b bs ih =>
    intro e he
    rw [loopTrace] at he
    rcases List.mem_append.mp he with first | following
    · simp only [bodyTrace, List.mem_append, List.mem_cons] at first
      rcases first with head | rfl | rest
      · apply safeSites os p g [5, 8] _ e head
        intro n hn
        simp at hn
        rcases hn with rfl | rfl <;> decide
      · apply safeEvent os p g 10 (by decide) _ none ?_ trivial
        apply Or.inr
        apply Or.inl
        have h := inside p.span p.bytes.length i g.spanValid (by simp at fits; omega)
        have hi := h.2
        change (address p.span i).toNat < p.span.toNat + p.bytes.length at hi
        exact ⟨h.1, by change (address p.span i).toNat + 1 ≤ p.span.toNat + p.bytes.length; omega⟩
      · apply safeSites os p g [13, 17, 21] _ e rest
        intro n hn
        simp at hn
        rcases hn with rfl | rfl | rfl <;> decide
    · by_cases valid : 48 ≤ b.toNat ∧ b.toNat ≤ 57
      · rw [if_pos valid] at following
        rcases List.mem_append.mp following with steps | tail
        · apply safeSites os p g [23, 27, 31, 35, 39] _ e steps
          intro n hn
          simp at hn
          rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [spanStep] at tail
          exact ih (i+1) (by simp at fits; omega) e tail
      · rw [if_neg valid] at following
        apply safeSites os p g [41] _ e following
        intro n hn
        simp at hn
        subst n
        decide

private theorem invariantTrace (os : OS) (p : Public) (g : EntryGeometry os.profile p) :
    ∀ e ∈ trace p, Safe os p e := by
  intro e member
  simp only [trace, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | middle | rfl | rfl | rfl
  · exact safeEvent os p g 0 (by decide) _ none (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩) trivial
  · exact safeEvent os p g 3 (by decide) none none trivial trivial
  · exact safeLoop os p g 0 p.bytes (by omega) e (by simpa [address] using middle)
  · exact safeEvent os p g 48 (by decide) none _ trivial ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact safeEvent os p g 51 (by decide) none none trivial trivial
  · apply safeEvent os p g 53 (by decide) _ none ?_ trivial
    cases os <;> exact Or.inr (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)

private theorem modelExec (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (reference (key (os := os) l s).bytes).2 := by
  let base := l.actualEntry
  let p := key (os := os) l s
  let a := initialized base s
  have start := enter base s h.pc h.image h.live
  have aLength : a.regs.rsi.toNat = p.bytes.length :=
    (bytesLength s.mem.read s.regs.rdi (extent s).toNat).symm
  have aContents : p.bytes = slice a.mem.read a.regs.rdi p.bytes.length := by
    rw [← aLength]
    rfl
  obtain ⟨u, ran, pc, mem, live, value, frame, sp⟩ :=
    loop base a p.bytes 0 rfl h.image h.live h.codeCanonical aLength rfl aContents
  have initFrame : Frame s a := by
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r i j k l m
    cases r <;> first | rfl | contradiction
  have before := frameTrans initFrame frame
  have outEq : u.regs.rdx = s.regs.rdx :=
    before.1 .rdx (by decide) (by decide) (by decide) (by decide) (by decide)
  have spEq : u.regs.rsp = s.regs.rsp := sp
  have apart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 54) :
      address base j ≠ address u.regs.rdx i := by
    rw [outEq]
    intro same
    have outIn := inside p.output 8 i h.geometry.outputValid hi
    have codeIn := inside p.entry 54 j (by cases os <;> exact h.geometry.codeValid) hj
    change address p.entry j = address p.output i at same
    exact h.geometry.separatedImage _ outIn (by rw [← same]; cases os <;> exact codeIn)
  have stackApart (i : Nat) (hi : i < 8) (j : Nat) (hj : j < 8) :
      address u.regs.rsp j ≠ address u.regs.rdx i := by
    rw [outEq, spEq]
    intro same
    have outIn := inside p.output 8 i h.geometry.outputValid hi
    have inStack := inside p.stack 8 j (by cases os <;> exact h.geometry.stackValid) hj
    change address p.stack j = address p.output i at same
    exact h.geometry.separatedStack _ outIn (by rw [← same]; cases os <;> exact inStack)
  have hImage : HasImage base u.mem := by rw [mem]; exact h.image
  have word : u.mem.readSize .q u.regs.rsp = callReturn l := by rw [mem, spEq]; exact h.returnWord
  obtain ⟨ending, finalFrame⟩ := finish base u (callReturn l) pc hImage live h.canonical word apart stackApart
  let t := finished u (callReturn l)
  have finalRun : Executes base (trace p) s t := by
    rw [outEq, spEq] at ending
    simpa only [trace, List.append_assoc] using join start (join ran ending)
  refine ⟨t, ⟨finalRun, rfl, ?_⟩, rfl, live, ?_, frameTrans before finalFrame, ?_⟩
  · intro e member eq
    apply h.returnOutside
    rw [← eq]
    exact (invariantTrace os p h.geometry e member).1
  · change u.regs.rsp + 8 = s.regs.rsp + 8
    rw [spEq]
  · change u.mem.writeSize .q u.regs.rdx u.regs.rax = _
    rw [outEq, mem, value, reference_correct p.bytes]
    rfl

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : Cpu) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (reference (key (os := os) l s).bytes).2 ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, sp, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, sp, frame, mem, eqTrace⟩
  apply completed m
  · intro l s t h run
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.2.1
    change t.mem.readSize .q p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read a = s.mem.read a) ∧ True
    rw [mem]
    refine ⟨roundtrip_readSize_writeSize_q _ _ _, ?_, trivial⟩
    intro a outside
    apply memoryOther
    intro i hi eq
    exact outside (eq ▸ inside p.output 8 i h.geometry.outputValid hi)
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := invariantTrace os (key (os := os) l s) h.geometry e member
    exact ⟨by cases os <;> exact code, read, write⟩
  · intro l s t h run
    have r := result l s t _ h run
    exact ⟨run.2.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      have bound := loopBound l.actualEntry s.regs.rdi (key (os := os) l s).bytes
      change (trace (key (os := os) l s)).length ≤ _
      simp only [trace, List.length_append, List.length_cons, List.length_nil]
      change 2 + (loopTrace l.actualEntry s.regs.rdi (key (os := os) l s).bytes).length + 3 ≤
        11 * (key (os := os) l s).bytes.length + 7
      omega
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    have pc := (invariantTrace os (key (os := os) l s) h.geometry e member).2.2.2
    change (if e.pc ∈ ordinary l.actualEntry then none else some _) = none
    exact if_pos (show e.pc ∈ ordinary l.actualEntry from pc)

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.DerDigits.X86_64
