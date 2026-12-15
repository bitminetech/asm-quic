import Expected.QuicRangesRemoveX86Trace
import Expected.QuicRangesRemoveX86Entry
import Proofs.QuicRangesRemoveX86Exit

namespace Quic.RangesRemove.X86_64
open X86

private theorem zeroFlag (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

private theorem byteMask (byte : BitVec 8) : byte.zeroExtend 64 &&& 0xff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt byte.isLt]

private theorem dwordMask (byte : BitVec 8) :
    byte.zeroExtend 64 &&& 0xffffffff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 32 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have h := byte.isLt; omega)]

private theorem loadCount (s : Cpu) (live : s.ms = none) :
    step ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}), 3⟩ s =
      move s .rcx (count s) (s.rip+3) := by
  simp [move, count, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Value.zext,
    Value.trunc, Value.writeView, Size.mask, Size.bytes, byteMask, dwordMask]

private theorem cmpCapacity (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ s =
      flagsAt s (Flags.sub .q s.regs.rcx (capacity s) s.flags) (s.rip+4) := by
  simp [capacity, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]
  rfl

private theorem errorStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = move s .rax 2 (s.rip+5) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, Value.writeView]

private theorem countDecision (n cap : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q n cap f) = decide (cap.toNat < n.toNat) := by
  change (!(Flags.sub .q n cap f).cf && !(Flags.sub .q n cap f).zf) = _
  rw [carry, zeroFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne, decide_eq_true_eq]
  constructor
  · intro ⟨notLess, different⟩
    have differentNat : n.toNat ≠ cap.toNat := fun same => different (BitVec.eq_of_toNat_eq same)
    omega
  · intro greater
    exact ⟨by omega, fun same => by rw [same] at greater; exact (Nat.lt_irrefl _ greater)⟩

private theorem jumpTaken (s : Cpu) (live : s.ms = none) (c : Cc) (disp : Val) (tgt : Val)
    (yes : c.eval s.flags = true) (target : s.rip + 2#64 + disp = tgt)
    (valid : canonical tgt = true) :
    step ⟨.jcc c disp, 2⟩ s = {s with rip := tgt} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, yes, Cpu.setRipChecked, target, valid]

private theorem jumpSkipped (s : Cpu) (live : s.ms = none) (c : Cc) (disp : Val) (tgt : Val)
    (no : c.eval s.flags = false) (target : s.rip + 2#64 = tgt) :
    step ⟨.jcc c disp, 2⟩ s = {s with rip := tgt} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, no, Cpu.setRip, target]

set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
theorem entry_framed :
  ∀ base s, HasImage base s.mem → s.ms = none → s.rip = base →
    canonical (addr base 67) = true → canonical (returnAddress s) = true →
    ∃ t, stableState t = stableState s ∧
      Traced base (entryTrace base s) s t ∧
      t.mem = s.mem ∧ t.ms = none ∧
      (∀ r : GPR, r ≠ .rax → r ≠ .rsp → r ≠ .r9 → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r) ∧
      (accepted s → t.rip = addr base 21 ∧ t.regs.rdi = s.regs.rdi ∧ t.regs.rsp = s.regs.rsp ∧
        t.regs.rdx = index s ∧ t.regs.rcx = count s ∧ t.regs.r9 = s.regs.rdi + 8) ∧
      (¬ accepted s → t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.regs.rax = 2) := by
  intro base s loaded live pc canon dest
  let n := count s
  let i := index s
  let cap := capacity s
  let p1 := move s .rcx n (addr base 3)
  let p2 := move p1 .rdx i (addr base 6)
  let p3 := flagsAt p2 (Flags.sub .q n cap s.flags) (addr base 10)
  let p4 := {p3 with rip := addr base 12}
  let p5 := flagsAt p4 (Flags.sub .q i n p4.flags) (addr base 15)
  let p6 := {p5 with rip := addr base 17}
  let good := move p6 .r9 (s.regs.rdi+8) (addr base 21)
  have preload {es t} (tail : Traced base es p3 t) : Traced base (preloadTrace base s ++ es) s t := by
    refine nextTraceAt 0 ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}), 3⟩ loaded live
      (by simp [pc, addr]) (by decide) (by decide +kernel) (t := p1) rfl ?_ ?_
    · rw [loadCount s live, pc]
      rfl
    refine nextTraceAt 3 ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi}), 3⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p2) rfl ?_ ?_
    · erw [load p1 .rdx .rsi 0 3 live]
      change move p1 .rdx (s.mem.readSize .q (s.regs.rsi + 0#64)) (addr base 3 + 3#64) = p2
      rw [BitVec.add_zero, show addr base 3 + 3#64 = addr base 6 from addr_add base 3 3]
      rfl
    refine nextTraceAt 6 ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p3) rfl ?_ tail
    rw [cmpCapacity p2 live]
    exact congrArg (flagsAt p2 (Flags.sub .q n cap s.flags)) (addr_add base 6 4)
  have safe (ok : ¬ cap.toNat < n.toNat) {es t} (tail : Traced base es p5 t) :
      Traced base (safeTrace base ++ es) p3 t := by
    refine nextTraceAt 10 ⟨.jcc .a 55, 2⟩ loaded live rfl (by decide) (by decide +kernel) (t := p4) rfl ?_ ?_
    · have c : Cc.eval .a p3.flags = false := by
        change Cc.eval .a (Flags.sub .q n cap s.flags) = false
        rw [countDecision, decide_eq_false ok]
      exact jumpSkipped p3 live .a 55 (addr base 12) c (addr_add base 10 2)
    refine nextTraceAt 12 ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ loaded live rfl (by decide)
      (by decide +kernel) (t := p5) rfl ?_ tail
    rw [cmp p4 .rdx .rcx 3 live]
    exact congrArg (flagsAt p4 (Flags.sub .q i n p4.flags)) (addr_add base 12 3)
  have reject {q : Cpu} (im : HasImage base q.mem) (qLive : q.ms = none)
      (qpc : q.rip = addr base 67) (target : canonical (returnAddress q) = true) :
      Traced base (rejectTrace base q.regs.rsp) q
        (let p := move q .rax 2 (addr base 72)
         {p with regs := {p.regs with rsp := q.regs.rsp+8}, rip := returnAddress q}) := by
    refine nextTraceAt 67 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ im qLive qpc (by decide)
      (by decide +kernel) (t := move q .rax 2 (addr base 72)) rfl ?_ ?_
    · rw [errorStatus q qLive, qpc]
      exact congrArg (move q .rax 2) (addr_add base 67 5)
    refine nextTraceAt 72 ⟨.ret, 1⟩ im qLive rfl (by decide) (by decide +kernel) rfl ?_ (.nil _)
    exact ret _ qLive target
  by_cases high : cap.toNat < n.toNat
  · let q := {p3 with rip := addr base 67}
    let reset := move q .rax 2 (addr base 72)
    let t := {reset with regs := {reset.regs with rsp := s.regs.rsp+8}, rip := returnAddress s}
    have run : Traced base (event base 10 :: rejectTrace base s.regs.rsp) p3 t := by
      refine nextTraceAt 10 ⟨.jcc .a 55, 2⟩ loaded live rfl (by decide)
        (by decide +kernel) (t := q) rfl ?_ ?_
      have c : Cc.eval .a p3.flags = true := by
        change Cc.eval .a (Flags.sub .q n cap s.flags) = true
        rw [countDecision, decide_eq_true high]
      have target : p3.rip+2#64+55#64 = addr base 67 := by
        change addr base 10 + 2#64 + 55#64 = _
        unfold addr
        bv_omega
      exact jumpTaken p3 live .a 55 (addr base 67) c target canon
      exact reject (q := q) loaded live rfl dest
    refine ⟨t, rfl, ?_, rfl, live, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · unfold entryTrace
      rw [if_pos high]
      exact preload run
    · intro r h0 h1 h2 h3 h4
      change ((((s.regs.set .rcx n).set .rdx i).set .rax 2).set .rsp (s.regs.rsp+8)).get r = _
      simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h0), Regs.get_set_ne _ _ _ _ (Ne.symm h1),
        Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
    · intro ok
      exact False.elim (Nat.not_lt_of_ge ok.1 high)
  · by_cases past : n.toNat ≤ i.toNat
    · let q := {p5 with rip := addr base 67}
      let reset := move q .rax 2 (addr base 72)
      let t := {reset with regs := {reset.regs with rsp := s.regs.rsp+8}, rip := returnAddress s}
      have run : Traced base (event base 15 :: rejectTrace base s.regs.rsp) p5 t := by
        refine nextTraceAt 15 ⟨.jcc .ae 50, 2⟩ loaded live rfl (by decide)
          (by decide +kernel) (t := q) rfl ?_ ?_
        have cf : p5.flags.cf = false := by
          change (Flags.sub .q i n p4.flags).cf = false
          rw [carry, decide_eq_false (Nat.not_lt_of_ge past)]
        have target : p5.rip+2#64+50#64 = addr base 67 := by
          change addr base 15 + 2#64 + 50#64 = _
          unfold addr
          bv_omega
        exact jumpTaken p5 live .ae 50 (addr base 67) (by change Bool.not p5.flags.cf = true; simp [cf]) target canon
        exact reject (q := q) loaded live rfl dest
      refine ⟨t, rfl, ?_, rfl, live, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · unfold entryTrace
        rw [if_neg high, if_pos past]
        exact preload (safe high run)
      · intro r h0 h1 h2 h3 h4
        change ((((s.regs.set .rcx n).set .rdx i).set .rax 2).set .rsp (s.regs.rsp+8)).get r = _
        simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h0), Regs.get_set_ne _ _ _ _ (Ne.symm h1),
          Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
      · intro ok
        exact False.elim (Nat.not_le_of_gt ok.2 past)
    · have run : Traced base [event base 15, event base 17] p5 good := by
        refine nextTraceAt 15 ⟨.jcc .ae 50, 2⟩ loaded live rfl (by decide)
          (by decide +kernel) (t := p6) rfl ?_ ?_
        · have cf : p5.flags.cf = true := by
            change (Flags.sub .q i n p4.flags).cf = true
            rw [carry, decide_eq_true (Nat.lt_of_not_ge past)]
          exact jumpSkipped p5 live .ae 50 (addr base 17)
            (by change Bool.not p5.flags.cf = false; simp [cf]) (addr_add base 15 2)
        refine nextTraceAt 17 ⟨.lea .q .r9 {base := some .rdi, disp := 8}, 4⟩ loaded live rfl (by decide)
          (by decide +kernel) (t := good) rfl ?_ (.nil _)
        erw [lea p6 .r9 .rdi 8 4 live]
        exact congrArg (move p6 .r9 (s.regs.rdi+8)) (addr_add base 17 4)
      refine ⟨good, rfl, ?_, rfl, live, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      · unfold entryTrace
        rw [if_neg high, if_neg past]
        exact preload (safe high run)
      · intro r h0 h1 h2 h3 h4
        change (((s.regs.set .rcx n).set .rdx i).set .r9 (s.regs.rdi+8)).get r = _
        simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h2), Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
      · intro impossible
        exact False.elim (impossible ⟨Nat.le_of_not_gt high, Nat.lt_of_not_ge past⟩)

theorem entry_traced : EntryTraceExpected := by
  intro base s image live pc canon dest
  obtain ⟨t, _, rest⟩ := entry_framed base s image live pc canon dest
  exact ⟨t, rest⟩

theorem entry : EntryExpected := by
  intro base s image live pc canon dest
  obtain ⟨t, trace, rest⟩ := entry_traced base s image live pc canon dest
  refine ⟨t, ?_, rest⟩
  have steps := traced_steps trace
  by_cases high : (capacity s).toNat < (count s).toNat
  · simpa [entryTrace, high, preloadTrace, rejectTrace] using steps
  · by_cases past : (count s).toNat ≤ (index s).toNat <;>
      simpa [entryTrace, high, past, preloadTrace, safeTrace, rejectTrace] using steps

end Quic.RangesRemove.X86_64
