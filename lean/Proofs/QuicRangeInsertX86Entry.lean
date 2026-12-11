import Expected.QuicRangeInsertX86Entry
import Proofs.QuicRangeInsertX86Iteration

namespace Quic.RangeInsert.X86_64
open X86

theorem zeroFlag (a b : Val) (f : Flags) :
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
    step ⟨.bin .cmp .q (.reg .r8) (.imm 12), 4⟩ s =
      flagsAt s (Flags.sub .q s.regs.r8 12 s.flags) (s.rip+4) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]
  rfl

private theorem errorStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = move s .rax 2 (s.rip+5) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask, Value.writeView]

theorem jumpTaken (s : Cpu) (live : s.ms = none) (c : Cc) (disp : Val) (tgt : Val)
    (yes : c.eval s.flags = true) (target : s.rip + 2#64 + disp = tgt)
    (valid : canonical tgt = true) :
    step ⟨.jcc c disp, 2⟩ s = {s with rip := tgt} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, yes, Cpu.setRipChecked, target, valid]

theorem jumpSkipped (s : Cpu) (live : s.ms = none) (c : Cc) (disp : Val) (tgt : Val)
    (no : c.eval s.flags = false) (target : s.rip + 2#64 = tgt) :
    step ⟨.jcc c disp, 2⟩ s = {s with rip := tgt} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, no, Cpu.setRip, target]

theorem ret (s : Cpu) (live : s.ms = none) (pc : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, pc, Value.writeView]

private theorem decrement (s : Cpu) (live : s.ms = none) :
    step ⟨.un .dec .q (.reg .r8), 3⟩ s =
      move (flagsAt s (Flags.dec .q s.regs.r8 s.flags) (s.rip+3)) .r8 (s.regs.r8-1) (s.rip+3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask, allOnes, Flags.subResult]

def clear (s : Cpu) : Cpu :=
  let (af, q) := s.undefBit
  move (flagsAt q (Flags.logic .d 0 af q.flags) (q.rip+2)) .rax 0 (q.rip+2)

theorem clearStatus (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clear s := by
  simp [clear, move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Value.writeView, Regs.get, Regs.set, Value.trunc, Size.mask]

theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Flags.sub .q a b f).cf && !(Flags.sub .q a b f).zf) = _
  rw [carry, zeroFlag]
  by_cases lt : a.toNat < b.toNat
  · have nlt : ¬ b.toNat < a.toNat := by omega
    simp [lt, nlt]
  · by_cases eqv : a = b
    · subst a
      simp
    · have nEq : a.toNat ≠ b.toNat := fun e => eqv (BitVec.eq_of_toNat_eq e)
      have gt : b.toNat < a.toNat := by omega
      simp [lt, gt, beq_eq_false_iff_ne.mpr eqv]

private theorem cmpIndex (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rsi) (.imm 12), 4⟩ s =
      flagsAt s (Flags.sub .q s.regs.rsi 12 s.flags) (s.rip + 4) := by
  simp [flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes]
  rfl

def returned (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := returnAddress s}

theorem discard_traced (base : Val) (s : Cpu) (loaded : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 97)
    (dest : canonical (returnAddress s) = true) :
    Traced base (discardTrace base s.regs.rsp) s (returned (clear s)) := by
  have alive : (clear s).ms = none := by simpa [clear, Cpu.undefBit, move, flagsAt] using live
  refine nextTraceAt 97 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ loaded live pc
    (by decide) (by decide +kernel) rfl (clearStatus s live) ?_
  have nextpc : (clear s).rip = addr base 99 := by
    change s.rip + 2 = _
    rw [pc]
    exact addr_add base 97 2
  refine nextTraceAt 99 ⟨.ret, 1⟩ loaded alive nextpc (by decide) (by decide +kernel) rfl ?_ (.nil _)
  exact ret _ alive dest

private theorem reject_traced (base : Val) (s : Cpu) (loaded : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 100)
    (dest : canonical (returnAddress s) = true) :
    Traced base (rejectTrace base s.regs.rsp) s (returned (move s .rax 2 (addr base 105))) := by
  refine nextTraceAt 100 ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ loaded live pc
    (by decide) (by decide +kernel) (t := move s .rax 2 (addr base 105)) rfl ?_ ?_
  · rw [errorStatus s live, pc]
    exact congrArg (move s .rax 2) (addr_add base 100 5)
  refine nextTraceAt 105 ⟨.ret, 1⟩ loaded live rfl (by decide) (by decide +kernel) rfl ?_ (.nil _)
  exact ret _ live dest

set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem entry_traced : EntryExpected := by
  intro base s loaded live pc canonError canonDiscard canonLoad dest
  let n := count s
  let i := index s
  let p₁ := move s .r8 n (addr base 4)
  let p₂ := move p₁ .rsi i (addr base 7)
  let p₃ := flagsAt p₂ (Flags.sub .q n 12 s.flags) (addr base 11)
  let p₄ := {p₃ with rip := addr base 13}
  let p₅ := flagsAt p₄ (Flags.sub .q i n p₄.flags) (addr base 16)
  let p₆ := {p₅ with rip := addr base 18}
  let p₇ := flagsAt p₆ (Flags.sub .q i 12 p₆.flags) (addr base 22)
  let p₈ := {p₇ with rip := addr base 24}
  let p₉ := flagsAt p₈ (Flags.sub .q n 12 p₈.flags) (addr base 28)
  have preload {es t} (tail : Traced base es p₃ t) :
      Traced base ([event base 0 (some (.read (s.regs.rdi + 72))), event base 4 (some (.read s.regs.rsi)),
          event base 7] ++ es) s t := by
    refine nextTraceAt 0 ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 72}), 4⟩ loaded live
      (by simp [pc, addr]) (by decide) (by decide +kernel) (t := p₁) rfl ?_ ?_
    · erw [load s .r8 .rdi 72 4 live, pc]
      rfl
    refine nextTraceAt 4 ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p₂) rfl ?_ ?_
    · erw [load p₁ .rsi .rsi 0 3 live]
      change move p₁ .rsi (s.mem.readSize .q (s.regs.rsi + 0#64)) (addr base 4 + 3#64) = p₂
      rw [BitVec.add_zero, show addr base 4 + 3#64 = addr base 7 from addr_add base 4 3]
      rfl
    refine nextTraceAt 7 ⟨.bin .cmp .q (.reg .r8) (.imm 12), 4⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p₃) rfl ?_ tail
    rw [cmpConst p₂ live]
    exact congrArg (flagsAt p₂ (Flags.sub .q n 12 s.flags)) (addr_add base 7 4)
  have bound (ok : ¬ 12 < n.toNat) {es t} (tail : Traced base es p₅ t) :
      Traced base ([event base 11, event base 13] ++ es) p₃ t := by
    refine nextTraceAt 11 ⟨.jcc .a 87, 2⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p₄) rfl ?_ ?_
    · apply jumpSkipped p₃ live .a 87 (addr base 13) _ (addr_add base 11 2)
      change Cc.eval .a (Flags.sub .q n 12 s.flags) = false
      rw [above]
      exact decide_eq_false ok
    refine nextTraceAt 13 ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p₅) rfl ?_ tail
    rw [cmp p₄ .rsi .r8 3 live]
    exact congrArg (flagsAt p₄ (Flags.sub .q i n p₄.flags)) (addr_add base 13 3)
  have indexed (ok : ¬ n.toNat < i.toNat) {es t} (tail : Traced base es p₇ t) :
      Traced base ([event base 16, event base 18] ++ es) p₅ t := by
    refine nextTraceAt 16 ⟨.jcc .a 82, 2⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p₆) rfl ?_ ?_
    · apply jumpSkipped p₅ live .a 82 (addr base 18) _ (addr_add base 16 2)
      change Cc.eval .a (Flags.sub .q i n p₄.flags) = false
      rw [above, decide_eq_false ok]
    refine nextTraceAt 18 ⟨.bin .cmp .q (.reg .rsi) (.imm 12), 4⟩ loaded live rfl
      (by decide) (by decide +kernel) (t := p₇) rfl ?_ tail
    rw [cmpIndex p₆ live]
    exact congrArg (flagsAt p₆ (Flags.sub .q i 12 p₆.flags)) (addr_add base 18 4)
  have eqIndex : Cc.eval .e p₇.flags = decide (i.toNat = 12) := by
    change (Flags.sub .q i 12 p₆.flags).zf = _
    rw [zeroFlag]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => h ▸ rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  by_cases high : 12 < n.toNat
  · let q := {p₃ with rip := addr base 100}
    let t := returned (move q .rax 2 (addr base 105))
    refine ⟨t, ?_, rfl, live, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · unfold entryTrace
      rw [if_pos high]
      apply preload
      refine nextTraceAt 11 ⟨.jcc .a 87, 2⟩ loaded live rfl
        (by decide) (by decide +kernel) (t := q) rfl ?_ (reject_traced base q loaded live rfl dest)
      apply jumpTaken p₃ live .a 87 (addr base 100) _ (by rw [BitVec.add_assoc]; exact addr_add base 11 89) canonError
      change Cc.eval .a (Flags.sub .q n 12 s.flags) = true
      rw [above]
      exact decide_eq_true high
    · intro r h₀ h₁ h₂ h₃ h₄ h₅
      cases r <;> first | contradiction | rfl
    · intro h
      exact False.elim (Nat.not_lt_of_ge h.1.1 high)
    · intro h
      exact False.elim (Nat.not_lt_of_ge h.1.1 high)
  · by_cases past : n.toNat < i.toNat
    · let q := {p₅ with rip := addr base 100}
      let t := returned (move q .rax 2 (addr base 105))
      refine ⟨t, ?_, rfl, live, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · unfold entryTrace
        rw [if_neg high, if_pos past]
        apply preload
        apply bound high
        refine nextTraceAt 16 ⟨.jcc .a 82, 2⟩ loaded live rfl
          (by decide) (by decide +kernel) (t := q) rfl ?_ (reject_traced base q loaded live rfl dest)
        apply jumpTaken p₅ live .a 82 (addr base 100) _ (by rw [BitVec.add_assoc]; exact addr_add base 16 84) canonError
        change Cc.eval .a (Flags.sub .q i n p₄.flags) = true
        rw [above, decide_eq_true past]
      · intro r h₀ h₁ h₂ h₃ h₄ h₅
        cases r <;> first | contradiction | rfl
      · intro h
        exact False.elim (Nat.not_lt_of_ge h.1.2 past)
      · intro h
        exact False.elim (Nat.not_lt_of_ge h.1.2 past)
    · have valid : accepted s := ⟨Nat.le_of_not_gt high, Nat.le_of_not_gt past⟩
      by_cases fullAppend : i.toNat = 12
      · let q := {p₇ with rip := addr base 97}
        let t := returned (clear q)
        refine ⟨t, ?_, rfl, live, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
        · unfold entryTrace
          rw [if_neg high, if_neg past, if_pos fullAppend]
          apply preload
          apply bound high
          apply indexed past
          refine nextTraceAt 22 ⟨.jcc .e 73, 2⟩ loaded live rfl
            (by decide) (by decide +kernel) (t := q) rfl ?_ (discard_traced base q loaded live rfl dest)
          apply jumpTaken p₇ live .e 73 (addr base 97) _ (by rw [BitVec.add_assoc]; exact addr_add base 22 75) canonDiscard
          rw [eqIndex, decide_eq_true fullAppend]
        · intro r h₀ h₁ h₂ h₃ h₄ h₅
          cases r <;> first | contradiction | rfl
        · intro h
          exact False.elim (Nat.ne_of_lt h.2 fullAppend)
        · intro h
          exact False.elim (h valid)
      · let q := {p₉ with rip := addr base 33}
        let d := {p₉ with rip := addr base 30}
        let full := move (flagsAt d (Flags.dec .q n d.flags) (addr base 33)) .r8 (n - 1) (addr base 33)
        have prepare (u : Cpu) (uLive : u.ms = none) (uPc : u.rip = addr base 33)
            (uMem : u.mem = s.mem) (uPn : u.regs.rdx = s.regs.rdx) :
            Traced base [event base 33 (some (.read s.regs.rdx)), event base 36] u
              (move (move u .rdx (packet s) (addr base 36)) .r9 u.regs.r8 (addr base 39)) := by
          have img : HasImage base u.mem := uMem.symm ▸ loaded
          let v := move u .rdx (packet s) (addr base 36)
          refine nextTraceAt 33 ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩ img uLive uPc
            (by decide) (by decide +kernel) (t := v) (by simp [observe, uPn]) ?_ ?_
          · erw [load u .rdx .rdx 0 3 uLive, uPc]
            rw [show addr base 33 + 3#64 = addr base 36 from addr_add base 33 3]
            change move u .rdx (u.mem.readSize .q (u.regs.rdx + 0#64)) (addr base 36) = v
            rw [BitVec.add_zero, uMem, uPn]
            rfl
          refine nextTraceAt 36 ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩ img uLive rfl
            (by decide) (by decide +kernel) rfl ?_ (.nil _)
          rw [mov v .r9 .r8 3 uLive]
          exact congrArg (move v .r9 u.regs.r8) (addr_add base 36 3)
        have safePrefix {es t} (tail : Traced base es p₉ t) :
            Traced base ([event base 22, event base 24] ++ es) p₇ t := by
          refine nextTraceAt 22 ⟨.jcc .e 73, 2⟩ loaded live rfl
            (by decide) (by decide +kernel) (t := p₈) rfl ?_ ?_
          · apply jumpSkipped p₇ live .e 73 (addr base 24) _ (addr_add base 22 2)
            rw [eqIndex, decide_eq_false fullAppend]
          refine nextTraceAt 24 ⟨.bin .cmp .q (.reg .r8) (.imm 12), 4⟩ loaded live rfl
            (by decide) (by decide +kernel) (t := p₉) rfl ?_ tail
          rw [cmpConst p₈ live]
          exact congrArg (flagsAt p₈ (Flags.sub .q n 12 p₈.flags)) (addr_add base 24 4)
        have below : Cc.eval .b p₉.flags = decide (n.toNat < 12) := by
          change (Flags.sub .q n 12 p₈.flags).cf = _
          exact carry _ _ _
        by_cases fullCount : n.toNat = 12
        · let t := move (move full .rdx (packet s) (addr base 36)) .r9 (n - 1) (addr base 39)
          refine ⟨t, ?_, rfl, live, ?_, ?_, ?_, ?_⟩
          · unfold entryTrace
            rw [if_neg high, if_neg past, if_neg fullAppend, if_pos fullCount]
            apply preload
            apply bound high
            apply indexed past
            apply safePrefix
            refine nextTraceAt 28 ⟨.jcc .b 3, 2⟩ loaded live rfl
              (by decide) (by decide +kernel) (t := d) rfl ?_ ?_
            · apply jumpSkipped p₉ live .b 3 (addr base 30) _ (addr_add base 28 2)
              rw [below, fullCount]
              decide
            refine nextTraceAt 30 ⟨.un .dec .q (.reg .r8), 3⟩ loaded live rfl
              (by decide) (by decide +kernel) (t := full) rfl ?_ (prepare full live rfl rfl rfl)
            rw [decrement d live]
            change move (flagsAt d (Flags.dec .q n d.flags) (addr base 30 + 3)) .r8 (n - 1) (addr base 30 + 3) = _
            rw [show addr base 30 + 3 = addr base 33 from addr_add base 30 3]
          · intro r h₀ h₁ h₂ h₃ h₄ h₅
            change (((((s.regs.set .r8 n).set .rsi i).set .r8 (n - 1)).set .rdx (packet s)).set .r9 (n - 1)).get r = _
            simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h₅), Regs.get_set_ne _ _ _ _ (Ne.symm h₄),
              Regs.get_set_ne _ _ _ _ (Ne.symm h₃), Regs.get_set_ne _ _ _ _ (Ne.symm h₂)]
          · intro _
            have cursor : n - 1 = insertionCursor s := by
              change n - 1 = (if n.toNat = 12 then n - 1 else n)
              simp only [if_pos fullCount]
            exact ⟨rfl, rfl, rfl, rfl, rfl, cursor, cursor⟩
          · intro h
            exact False.elim (fullAppend h.2)
          · intro h
            exact False.elim (h valid)
        · let t := move (move q .rdx (packet s) (addr base 36)) .r9 n (addr base 39)
          refine ⟨t, ?_, rfl, live, ?_, ?_, ?_, ?_⟩
          · unfold entryTrace
            rw [if_neg high, if_neg past, if_neg fullAppend, if_neg fullCount]
            apply preload
            apply bound high
            apply indexed past
            apply safePrefix
            refine nextTraceAt 28 ⟨.jcc .b 3, 2⟩ loaded live rfl
              (by decide) (by decide +kernel) (t := q) rfl ?_ (prepare q live rfl rfl rfl)
            apply jumpTaken p₉ live .b 3 (addr base 33) _ (by rw [BitVec.add_assoc]; exact addr_add base 28 5) canonLoad
            rw [below, decide_eq_true (by omega)]
          · intro r h₀ h₁ h₂ h₃ h₄ h₅
            change ((((s.regs.set .r8 n).set .rsi i).set .rdx (packet s)).set .r9 n).get r = _
            simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h₅), Regs.get_set_ne _ _ _ _ (Ne.symm h₄),
              Regs.get_set_ne _ _ _ _ (Ne.symm h₃), Regs.get_set_ne _ _ _ _ (Ne.symm h₂)]
          · intro _
            have cursor : n = insertionCursor s := by
              change n = (if n.toNat = 12 then n - 1 else n)
              simp only [if_neg fullCount]
            exact ⟨rfl, rfl, rfl, rfl, rfl, cursor, cursor⟩
          · intro h
            exact False.elim (fullAppend h.2)
          · intro h
            exact False.elim (h valid)

end Quic.RangeInsert.X86_64
