import Expected.QuicRangeRemoveX86Trace
import Expected.QuicRangeRemoveX86Entry
import Proofs.QuicRangeRemoveX86Exit

namespace Quic.RangeRemove.X86_64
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

private theorem cmpConst (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm 12), 4⟩ s =
      flagsAt s (Flags.sub .q s.regs.rdx 12 s.flags) (s.rip+4) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]
  rfl

private theorem errorStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = move s .rax 2 (s.rip+5) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, Value.writeView]

private theorem countDecision (n : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q n 12 f) = decide (12 < n.toNat) := by
  change (!(Flags.sub .q n 12 f).cf && !(Flags.sub .q n 12 f).zf) = _
  rw [carry, zeroFlag]
  change (!decide (n.toNat < 12) && !(n == 12)) = _
  by_cases h : 12 < n.toNat
  · have cf : ¬n.toNat < 12 := by change ¬ n.toNat < 12; omega
    have zf : n ≠ 12 := by
      intro value
      rw [value] at h
      contradiction
    rw [decide_eq_false cf, beq_eq_false_iff_ne.mpr zf, decide_eq_true h]
    rfl
  · by_cases less : n.toNat < 12
    · rw [decide_eq_true less, decide_eq_false h]
      rfl
    · have same : n = 12 := BitVec.eq_of_toNat_eq (by
        change ¬ n.toNat < 12 at less
        change n.toNat = 12
        omega)
      rw [same]
      decide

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
theorem entry_traced : EntryTraceExpected := by
  intro base s loaded live pc canon dest
  let n := count s
  let i := index s
  let p1 := move s .rdx n (addr base 4)
  let p2 := move p1 .rsi i (addr base 7)
  let p3 := flagsAt p2 (Flags.sub .q n 12 s.flags) (addr base 11)
  let p4 := {p3 with rip := addr base 13}
  let p5 := flagsAt p4 (Flags.sub .q i n p4.flags) (addr base 16)
  let p6 := {p5 with rip := addr base 18}
  let good := move p6 .rcx (s.regs.rdi+80) (addr base 22)
  have preload {es t} (tail : Traced base es p3 t) : Traced base (preloadTrace base s ++ es) s t := by
    refine nextTraceAt 0 ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 72}), 4⟩ loaded live
      (by simp [pc, addr]) (by decide) (by decide +kernel) (t := p1) rfl ?_ ?_
    · erw [load s .rdx .rdi 72 4 live, pc]
      rfl
    refine nextTraceAt 4 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p2) rfl ?_ ?_
    · erw [load p1 .rsi .rsi 0 3 live]
      change move p1 .rsi (s.mem.readSize .q (s.regs.rsi + 0#64)) (addr base 4 + 3#64) = p2
      rw [BitVec.add_zero, show addr base 4 + 3#64 = addr base 7 from addr_add base 4 3]
      rfl
    refine nextTraceAt 7 ⟨.bin .cmp .q (.reg .rdx) (.imm 12), 4⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p3) rfl ?_ tail
    rw [cmpConst p2 live]
    exact congrArg (flagsAt p2 (Flags.sub .q n 12 s.flags)) (addr_add base 7 4)
  have safe (ok : ¬ 12 < n.toNat) {es t} (tail : Traced base es p5 t) :
      Traced base (safeTrace base ++ es) p3 t := by
    refine nextTraceAt 11 ⟨.jcc .a 58, 2⟩ loaded live rfl (by decide) (by decide +kernel) (t := p4) rfl ?_ ?_
    · have c : Cc.eval .a p3.flags = false := by
        change Cc.eval .a (Flags.sub .q n 12 s.flags) = false
        rw [countDecision, decide_eq_false ok]
      exact jumpSkipped p3 live .a 58 (addr base 13) c (addr_add base 11 2)
    refine nextTraceAt 13 ⟨.bin .cmp .q (.reg .rsi) (.reg .rdx), 3⟩ loaded live rfl (by decide)
      (by decide +kernel) (t := p5) rfl ?_ tail
    rw [cmp p4 .rsi .rdx 3 live]
    exact congrArg (flagsAt p4 (Flags.sub .q i n p4.flags)) (addr_add base 13 3)
  have reject {q : Cpu} (im : HasImage base q.mem) (qLive : q.ms = none)
      (qpc : q.rip = addr base 71) (target : canonical (returnAddress q) = true) :
      Traced base (rejectTrace base q.regs.rsp) q
        (let p := move q .rax 2 (addr base 76)
         {p with regs := {p.regs with rsp := q.regs.rsp+8}, rip := returnAddress q}) := by
    refine nextTraceAt 71 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ im qLive qpc (by decide)
      (by decide +kernel) (t := move q .rax 2 (addr base 76)) rfl ?_ ?_
    · rw [errorStatus q qLive, qpc]
      exact congrArg (move q .rax 2) (addr_add base 71 5)
    refine nextTraceAt 76 ⟨.ret, 1⟩ im qLive rfl (by decide) (by decide +kernel) rfl ?_ (.nil _)
    exact ret _ qLive target
  by_cases high : 12 < n.toNat
  · let q := {p3 with rip := addr base 71}
    let reset := move q .rax 2 (addr base 76)
    let t := {reset with regs := {reset.regs with rsp := s.regs.rsp+8}, rip := returnAddress s}
    have run : Traced base (event base 11 :: rejectTrace base s.regs.rsp) p3 t := by
      refine nextTraceAt 11 ⟨.jcc .a 58, 2⟩ loaded live rfl (by decide)
        (by decide +kernel) (t := q) rfl ?_ ?_
      have c : Cc.eval .a p3.flags = true := by
        change Cc.eval .a (Flags.sub .q n 12 s.flags) = true
        rw [countDecision, decide_eq_true high]
      have target : p3.rip+2#64+58#64 = addr base 71 := by
        change addr base 11 + 2#64 + 58#64 = _
        unfold addr
        bv_omega
      exact jumpTaken p3 live .a 58 (addr base 71) c target canon
      exact reject (q := q) loaded live rfl dest
    refine ⟨t, ?_, rfl, live, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · unfold entryTrace
      rw [if_pos high]
      exact preload run
    · intro r h0 h1 h2 h3 h4
      change ((((s.regs.set .rdx n).set .rsi i).set .rax 2).set .rsp (s.regs.rsp+8)).get r = _
      simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h0), Regs.get_set_ne _ _ _ _ (Ne.symm h1),
        Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
    · intro ok
      exact False.elim (Nat.not_lt_of_ge ok.1 high)
  · by_cases past : n.toNat ≤ i.toNat
    · let q := {p5 with rip := addr base 71}
      let reset := move q .rax 2 (addr base 76)
      let t := {reset with regs := {reset.regs with rsp := s.regs.rsp+8}, rip := returnAddress s}
      have run : Traced base (event base 16 :: rejectTrace base s.regs.rsp) p5 t := by
        refine nextTraceAt 16 ⟨.jcc .ae 53, 2⟩ loaded live rfl (by decide)
          (by decide +kernel) (t := q) rfl ?_ ?_
        have cf : p5.flags.cf = false := by
          change (Flags.sub .q i n p4.flags).cf = false
          rw [carry, decide_eq_false (Nat.not_lt_of_ge past)]
        have target : p5.rip+2#64+53#64 = addr base 71 := by
          change addr base 16 + 2#64 + 53#64 = _
          unfold addr
          bv_omega
        exact jumpTaken p5 live .ae 53 (addr base 71) (by change Bool.not p5.flags.cf = true; simp [cf]) target canon
        exact reject (q := q) loaded live rfl dest
      refine ⟨t, ?_, rfl, live, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · unfold entryTrace
        rw [if_neg high, if_pos past]
        exact preload (safe high run)
      · intro r h0 h1 h2 h3 h4
        change ((((s.regs.set .rdx n).set .rsi i).set .rax 2).set .rsp (s.regs.rsp+8)).get r = _
        simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h0), Regs.get_set_ne _ _ _ _ (Ne.symm h1),
          Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
      · intro ok
        exact False.elim (Nat.not_le_of_gt ok.2 past)
    · have run : Traced base [event base 16, event base 18] p5 good := by
        refine nextTraceAt 16 ⟨.jcc .ae 53, 2⟩ loaded live rfl (by decide)
          (by decide +kernel) (t := p6) rfl ?_ ?_
        · have cf : p5.flags.cf = true := by
            change (Flags.sub .q i n p4.flags).cf = true
            rw [carry, decide_eq_true (Nat.lt_of_not_ge past)]
          exact jumpSkipped p5 live .ae 53 (addr base 18)
            (by change Bool.not p5.flags.cf = false; simp [cf]) (addr_add base 16 2)
        refine nextTraceAt 18 ⟨.lea .q .rcx {base := some .rdi, disp := 80}, 4⟩ loaded live rfl (by decide)
          (by decide +kernel) (t := good) rfl ?_ (.nil _)
        erw [lea p6 .rcx .rdi 80 4 live]
        exact congrArg (move p6 .rcx (s.regs.rdi+80)) (addr_add base 18 4)
      refine ⟨good, ?_, rfl, live, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      · unfold entryTrace
        rw [if_neg high, if_neg past]
        exact preload (safe high run)
      · intro r h0 h1 h2 h3 h4
        change (((s.regs.set .rdx n).set .rsi i).set .rcx (s.regs.rdi+80)).get r = _
        simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h2), Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
      · intro impossible
        exact False.elim (impossible ⟨Nat.le_of_not_gt high, Nat.lt_of_not_ge past⟩)

theorem entry : EntryExpected := by
  intro base s image live pc canon dest
  obtain ⟨t, trace, rest⟩ := entry_traced base s image live pc canon dest
  refine ⟨t, ?_, rest⟩
  have steps := traced_steps trace
  by_cases high : 12 < (count s).toNat
  · simpa [entryTrace, high, preloadTrace, rejectTrace] using steps
  · by_cases past : (count s).toNat ≤ (index s).toNat <;>
      simpa [entryTrace, high, past, preloadTrace, safeTrace, rejectTrace] using steps

end Quic.RangeRemove.X86_64
