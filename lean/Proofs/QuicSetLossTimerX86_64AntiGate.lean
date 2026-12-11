import Expected.QuicSetLossTimerX86_64AntiGate

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem fetchOffset (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (h : off < 2^64) (pc : s.rip = base + BitVec.ofNat 64 off)
    (loaded : memoryImage base s.mem = image) (exactInstr : decode (image.drop off) = some i) :
    fetch base s = some i := by
  unfold fetch
  rw [loaded, pc]
  have cancels : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancels, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem jumpTaken (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 2#64 + disp) = true) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64 + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem jumpSkipped (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

private theorem zeroFlag (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  have zero : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using zero

private theorem handshakeMasked (word : Val) :
    (word &&& 8#64) = 0#64 ↔ handshakeBit word = false := by
  have mask (i : Nat) (h : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && (2^3 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow]
    simp [h]
  constructor
  · intro clear
    have bit := congrArg (fun v : Val => v.getLsbD 3) clear
    simpa [handshakeBit] using bit
  · intro clear
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases h : 3 = i
    · subst i
      simpa [handshakeBit] using clear
    · simp [h]

theorem anti_gate_with_ambient
    (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = base + 243)
    (img : memoryImage base s.mem = image) (commit : canonical (base + 337) = true) :
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 6 ∧
      t.rip = base + (if antiEligible s then 266 else 337) ∧ t.ms = none ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  let role := s.mem.readSize .q (s.regs.rbx + 16)
  let flags := s.mem.readSize .q (s.regs.rbx + flagsOffset)
  let a : Cpu := {s with rip := base + 247, flags := Flags.sub .q s.regs.r12 (-1) s.flags}
  let b : Cpu := {a with rip := base + 249}
  let c : Cpu := {b with rip := base + 254, flags := Flags.sub .q role 0 b.flags}
  let d : Cpu := {c with rip := base + 256}
  let e : Cpu := {d with
    rip := base + 264
    flags := Flags.logic .q (flags &&& 8) d.undefBit.1 d.flags
    oracle := d.undefBit.2.oracle}
  let stop (u : Cpu) : Cpu := {u with rip := base + 337}
  let enter : Cpu := {e with rip := base + 266}
  let i0 : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  let i1 : Instr := ⟨.jcc .ne 88, 2⟩
  let i2 : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  let i3 : Instr := ⟨.jcc .ne 81, 2⟩
  let i4 : Instr := ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  let i5 : Instr := ⟨.jcc .ne 71, 2⟩
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have ha : step i0 s = a := by
    simp [i0, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, BitVec.add_assoc]
  have hc : step i2 b = c := by
    simp [i2, a, b, c, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, Ea.addr, Ea.offset, BitVec.add_assoc, role]
  have he : step i4 d = e := by
    simp [i4, a, b, c, d, e, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, Ea.addr, Ea.offset, BitVec.add_assoc, flags, flagsOffset, Cpu.undefBit]
  have unset : a.flags.zf = (s.regs.r12 == 0xffffffffffffffff#64) := zeroFlag _ _ _
  have client : c.flags.zf = (role == 0#64) := zeroFlag _ _ _
  have noConfirm : e.flags.zf = !handshakeBit flags := by
    change (Flags.logic .q (flags &&& 8) _ _).zf = _
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.not_eq_true']
    change (flags &&& 8#64 &&& 0xffffffffffffffff#64) = 0#64 ↔ _
    rw [ones]
    exact handshakeMasked flags
  have bail (u : Cpu) (disp : Val) (alive : u.ms = none) (cond : Cc.eval .ne u.flags = true)
      (loc : u.rip + 2#64 + disp = base + 337) :
      step ⟨.jcc .ne disp, 2⟩ u = stop u :=
    (jumpTaken u .ne disp alive cond (loc.symm ▸ commit)).trans (by rw [loc])
  have pass (u : Cpu) (disp dest : Val) (alive : u.ms = none) (cond : Cc.eval .ne u.flags = false)
      (loc : u.rip + 2#64 = dest) :
      step ⟨.jcc .ne disp, 2⟩ u = {u with rip := dest} :=
    (jumpSkipped u .ne disp alive cond).trans (by rw [loc])
  have f0 := fetchOffset base s 243 i0 (by decide) pc img (by decide)
  have f1 := fetchOffset base a 247 i1 (by decide) rfl img (by decide)
  have f2 := fetchOffset base b 249 i2 (by decide) rfl img (by decide)
  have f3 := fetchOffset base c 254 i3 (by decide) rfl img (by decide)
  have f4 := fetchOffset base d 256 i4 (by decide) rfl img (by decide)
  have f5 := fetchOffset base e 264 i5 (by decide) rfl img (by decide)
  have one (u v t : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have first {t : Cpu} {trace : List Event} (tail : Fetched base a trace t) :=
    one s a t i0 live f0 ha tail
  by_cases hMin : s.regs.r12 = 0xffffffffffffffff#64
  · have hb : step i1 a = b :=
      pass a 88 (base + 249) live (by simp [Cc.eval, unset, hMin])
        (by change base + 247#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
    have second {t : Cpu} {trace : List Event} (tail : Fetched base c trace t) :=
      first (one a b t i1 live f1 hb (one b c t i2 live f2 hc tail))
    by_cases hRole : role = 0#64
    · have hd : step i3 c = d :=
        pass c 81 (base + 256) live (by simp [Cc.eval, client, hRole])
          (by change base + 254#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
      have third {t : Cpu} {trace : List Event} (tail : Fetched base e trace t) :=
        second (one c d t i3 live f3 hd (one d e t i4 live f4 he tail))
      by_cases confirmed : handshakeBit flags = true
      · have no : ¬antiEligible s := fun h => Bool.noConfusion (h.2.2.symm.trans confirmed)
        rw [if_neg no]
        have hs : step i5 e = stop e :=
          bail e 71 live (by simp [Cc.eval, noConfirm, confirmed])
            (by change base + 264#64 + 2#64 + 71#64 = _; simp only [BitVec.add_assoc]; rfl)
        refine ⟨_, stop e, third (one e _ _ i5 live f5 hs (.done _)), ?_, rfl, live, rfl, rfl, rfl⟩
        change 6 ≤ 6
        decide
      · have unconfirmed := Bool.eq_false_iff.mpr confirmed
        have yes : antiEligible s := ⟨hMin, hRole, unconfirmed⟩
        rw [if_pos yes]
        have hs : step i5 e = enter :=
          pass e 71 (base + 266) live (by simp [Cc.eval, noConfirm, unconfirmed])
            (by change base + 264#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
        refine ⟨_, enter, third (one e _ _ i5 live f5 hs (.done _)), ?_, rfl, live, rfl, rfl, rfl⟩
        change 6 ≤ 6
        decide
    · have no : ¬antiEligible s := fun h => hRole h.2.1
      rw [if_neg no]
      have hs : step i3 c = stop c :=
        bail c 81 live (by simp [Cc.eval, client, hRole])
          (by change base + 254#64 + 2#64 + 81#64 = _; simp only [BitVec.add_assoc]; rfl)
      refine ⟨_, stop c, second (one c _ _ i3 live f3 hs (.done _)), ?_, rfl, live, rfl, rfl, rfl⟩
      change 4 ≤ 6
      decide
  · have no : ¬antiEligible s := fun h => hMin h.1
    rw [if_neg no]
    have hs : step i1 a = stop a :=
      bail a 88 live (by simp [Cc.eval, unset, hMin])
        (by change base + 247#64 + 2#64 + 88#64 = _; simp only [BitVec.add_assoc]; rfl)
    refine ⟨_, stop a, first (one a _ _ i1 live f1 hs (.done _)), ?_, rfl, live, rfl, rfl, rfl⟩
    change 2 ≤ 6
    decide

theorem anti_gate_equal : AntiGateExpected := by
  intro base s live pc img commit
  obtain ⟨trace, t, run, timing, ip, alive, regs, mem, _⟩ :=
    anti_gate_with_ambient base s live pc img commit
  exact ⟨trace, t, run, timing, ip, alive, regs, mem⟩

end Quic.SetLossTimer.X86_64
