import Expected.QuicSetLossTimerRFCX86_64PeriodSchedule
import Expected.QuicSetLossTimerRFCX86_64PeriodStatus

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem nextAddr (base : Val) (anti : Bool) (a b : Nat) :
    statusAt base anti a + BitVec.ofNat 64 b = statusAt base anti (a + b) := by
  simp only [statusAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem period_status_with_ambient :
  ∀ (base : Val) (anti : Bool) (s : Cpu),
    s.ms = none → s.rip = periodContinuation base anti → memoryImage base s.mem = image →
    canonical (statusAt base anti 12) = true → canonical (statusAt base anti 19) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace.length = (if s.regs.rax = 0#64 then 4 else 3) ∧
      t.rip = statusAt base anti 19 ∧ t.ms = none ∧
      t.regs = {s.regs with rax := returnedPeriod s} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s ∧
      trace = statusSchedule base anti s.regs.rsp s.regs.rax := by
  intro base anti s live pc img failCanonical resumeCanonical
  have loc : s.rip = statusAt base anti 0 := by rw [pc]; cases anti <;> rfl
  let a : Cpu := {s with
    rip := statusAt base anti 3
    flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags
    oracle := s.undefBit.2.oracle}
  let ok : Cpu := {a with rip := statusAt base anti 5}
  let fail : Cpu := {a with rip := statusAt base anti 12}
  let load : Cpu := {ok with rip := statusAt base anti 10, regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp + 8)}}
  let t : Cpu := {a with rip := statusAt base anti 19, regs := {s.regs with rax := returnedPeriod s}}
  let itest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  let ijne : Instr := ⟨.jcc .ne 7, 2⟩
  let iload : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  let ijump : Instr := ⟨.jmp (.rel 7), 2⟩
  let ioverflow : Instr := ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  have ones (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have ha : step itest s = a := by
    simp [itest, a, loc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, ones, Cpu.undefBit, nextAddr]
  have zero : a.flags.zf = (s.regs.rax == 0#64) := by
    simp [a, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, ones]
  have hok (status : s.regs.rax = 0#64) : step ijne a = ok := by
    have test : Cc.eval .ne a.flags = false := by simp [Cc.eval, zero, status]
    simp only [ijne, step, Cpu.stopped, show a.ms = none from live, Option.isSome_none,
      Bool.false_eq_true, if_false, Op.lockIllegal]
    simpa only [test, Bool.false_eq_true, if_false, Cpu.setRip] using
      (show {a with rip := a.rip + 2#64} = ok by
        change {a with rip := statusAt base anti 3 + 2#64} = ok
        rw [nextAddr])
  have failAt : a.rip + 2#64 + 7#64 = statusAt base anti 12 := by
    change statusAt base anti 3 + 2#64 + 7#64 = _
    simp only [nextAddr]
  have hfail (status : s.regs.rax ≠ 0#64) : step ijne a = fail := by
    have test : Cc.eval .ne a.flags = true := by simp [Cc.eval, zero, status]
    simp only [ijne, step, Cpu.stopped, show a.ms = none from live, Option.isSome_none,
      Bool.false_eq_true, if_false, Op.lockIllegal]
    simp [test, Cpu.setRipChecked, failAt, failCanonical, fail]
  have hload : step iload ok = load := by
    simp [iload, a, ok, load, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.addr, Ea.offset, nextAddr]
  have resumeAt : load.rip + 2#64 + 7#64 = statusAt base anti 19 := by
    change statusAt base anti 10 + 2#64 + 7#64 = _
    simp only [nextAddr]
  have hjump (status : s.regs.rax = 0#64) : step ijump load = t := by
    simp only [ijump, step, Cpu.stopped, show load.ms = none from live, Option.isSome_none,
      Bool.false_eq_true, if_false, Op.lockIllegal]
    simp [resumeAt, Cpu.setRipChecked, resumeCanonical, t, load, ok, a, returnedPeriod, status]
  have hover (status : s.regs.rax ≠ 0#64) : step ioverflow fail = t := by
    simp [ioverflow, fail, a, t, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
      Value.trunc, Size.mask, ones, nextAddr, returnedPeriod, status]
    rfl
  have fetchAt (u : Cpu) (k : Nat) (hi : k ≤ 12) (wherePC : u.rip = statusAt base anti k)
      (same : u.mem = s.mem) (i : Instr)
      (decodes : decode (image.drop (statusOffset anti + k)) = some i) : fetch base u = some i := by
    unfold fetch statusAt at *
    rw [same, img, wherePC]
    have cancel : base + BitVec.ofNat 64 (statusOffset anti + k) - base =
        BitVec.ofNat 64 (statusOffset anti + k) := by bv_omega
    have size : statusOffset anti + k < 2^64 := by cases anti <;> simp [statusOffset] <;> omega
    rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
  have f0 := fetchAt s 0 (by decide) loc rfl itest (by cases anti <;> decide)
  have f1 := fetchAt a 3 (by decide) rfl rfl ijne (by cases anti <;> decide)
  have f2 := fetchAt ok 5 (by decide) rfl rfl iload (by cases anti <;> decide)
  have f3 := fetchAt load 10 (by decide) rfl rfl ijump (by cases anti <;> decide)
  have f4 := fetchAt fail 12 (by decide) rfl rfl ioverflow (by cases anti <;> decide)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  by_cases status : s.regs.rax = 0#64
  · have run := one s a itest live f0 ha <| one a ok ijne live f1 (hok status) <|
      one ok load iload live f2 hload <| one load t ijump live f3 (hjump status) (.done t)
    refine ⟨_, t, run, by simp [status], rfl, live, rfl, rfl, rfl, ?_⟩
    simp [statusSchedule, status, observe, Quic.PTOPeriod.X86_64.observe, loc, a, ok, load, fail,
      itest, ijne, iload, ijump, ioverflow, Ea.addr, Ea.offset, Cpu.getReg, Regs.get]
  · have run := one s a itest live f0 ha <| one a fail ijne live f1 (hfail status) <|
      one fail t ioverflow live f4 (hover status) (.done t)
    refine ⟨_, t, run, by simp [status], rfl, live, rfl, rfl, rfl, ?_⟩
    simp [statusSchedule, status, observe, Quic.PTOPeriod.X86_64.observe, loc, a, ok, load, fail,
      itest, ijne, iload, ijump, ioverflow, Ea.addr, Ea.offset, Cpu.getReg, Regs.get]

theorem period_status_equal : PeriodStatusExpected := by
  intro base anti s live pc img faultTarget resumeTarget
  obtain ⟨trace, t, run, timing, pc, alive, regs, mem, _, _⟩ := period_status_with_ambient base anti s live pc img faultTarget resumeTarget
  exact ⟨trace, t, run, timing, pc, alive, regs, mem⟩

end Quic.SetLossTimer.RFC9002.X86_64
