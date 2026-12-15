import Expected.QuicSetLossTimerRFCX86_64PeriodSchedule
import Expected.QuicSetLossTimerRFCX86_64Deadline
import Proofs.QuicSetLossTimerArithmetic

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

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

private theorem nextAddr (base : Val) (anti : Bool) (a b : Nat) :
    clampAt base anti a + BitVec.ofNat 64 b = clampAt base anti (a + b) := by
  simp only [clampAt, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem deadline_with_ambient :
  ∀ (base : Val) (anti : Bool) (s : Cpu),
    s.ms = none → s.rip = base + BitVec.ofNat 64 (addOffset anti) → memoryImage base s.mem = image →
    canonical (clampAt base anti 8) = true → canonical (clampAt base anti 15) = true →
    let origin := s.mem.readSize .q (originAddress anti s)
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 5 ∧
      t.rip = clampAt base anti 15 ∧ t.ms = none ∧
      t.regs = {s.regs with rax := deadline origin s.regs.rax.toNat} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s ∧
      trace = clampSchedule base anti (originAddress anti s) origin s.regs.rax := by
  intro base anti s live pc img clampCap endCap
  let period := s.regs.rax
  let origin := s.mem.readSize .q (originAddress anti s)
  let sum := origin + period
  let carry := sum.toNat < period.toNat
  let a : Cpu := {s with
    rip := clampAt base anti 0
    regs := {s.regs with rax := sum}
    flags := Flags.add .q period origin s.flags}
  let b : Cpu := {a with rip := clampAt base anti 2}
  let c : Cpu := {b with rip := clampAt base anti 6, flags := Flags.sub .q sum unset b.flags}
  let ac : Cpu := {a with rip := clampAt base anti 8}
  let cc : Cpu := {c with rip := clampAt base anti 8}
  let fresh (u : Cpu) : Cpu := {u with rip := clampAt base anti 15, regs := {s.regs with rax := latest}}
  let valid : Cpu := {c with rip := clampAt base anti 15}
  let iadd : Instr := if anti then ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
    else ⟨.bin .add .q (.reg .rax) (.mem {base := some .r13, disp := 64}), 4⟩
  let ijb : Instr := ⟨.jcc .b 6, 2⟩
  let icmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  let ijne : Instr := ⟨.jcc .ne 7, 2⟩
  let iclamp : Instr := ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have ha : step iadd s = a := by
    cases anti <;>
      simp [iadd, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Regs.get, Regs.set, Value.writeView, Value.trunc, Flags.addResult, Size.mask,
        ones, Ea.addr, Ea.offset, period, origin, originAddress, spaceSentOffset, sum,
        addOffset, addWidth, clampAt, BitVec.add_assoc] <;> exact BitVec.add_comm _ _
  have carryFlag : a.flags.cf = decide carry := by
    simp [a, carry, sum, Flags.add, Flags.addCF, Value.uval, Size.bits, BitVec.toNat_add]
    have o := origin.isLt
    have p := period.isLt
    omega
  have zero : c.flags.zf = (sum == unset) := zeroFlag _ _ _
  have hb (fits : ¬carry) : step ijb a = b := by
    have test : Cc.eval .b a.flags = false := by simp [Cc.eval, carryFlag, fits]
    exact (jumpSkipped a .b 6 live test).trans (by rw [show a.rip = _ from rfl, nextAddr])
  have hac (overflow : carry) : step ijb a = ac := by
    have test : Cc.eval .b a.flags = true := by simp [Cc.eval, carryFlag, overflow]
    have target : a.rip + 2#64 + 6#64 = clampAt base anti 8 := by
      change clampAt base anti 0 + 2#64 + 6#64 = _
      simp only [nextAddr]
    refine (jumpTaken a .b 6#64 live test (by rw [target]; exact clampCap)).trans ?_
    rw [target]
  have hc : step icmp b = c := by
    simp [icmp, b, a, c, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, nextAddr]
    rfl
  have hcc (hit : sum = unset) : step ijne c = cc := by
    have test : Cc.eval .ne c.flags = false := by simp [Cc.eval, zero, hit]
    exact (jumpSkipped c .ne 7 live test).trans (by rw [show c.rip = _ from rfl, nextAddr])
  have hvalid (safe : sum ≠ unset) : step ijne c = valid := by
    have test : Cc.eval .ne c.flags = true := by simp [Cc.eval, zero, safe]
    have target : c.rip + 2#64 + 7#64 = clampAt base anti 15 := by
      change clampAt base anti 6 + 2#64 + 7#64 = _
      simp only [nextAddr]
    refine (jumpTaken c .ne 7#64 live test (by rw [target]; exact endCap)).trans ?_
    rw [target]
  have hclamp {u : Cpu} (uLive : u.ms = none) (loc : u.rip = clampAt base anti 8)
      (regs : u.regs = {s.regs with rax := sum}) : step iclamp u = fresh u := by
    simp [iclamp, fresh, step, Cpu.stopped, uLive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
      Value.trunc, Size.mask, ones, nextAddr, loc, regs]
    rfl
  have fetchAt (u : Cpu) (k : Nat) (hi : k ≤ 425) (loc : u.rip = base + BitVec.ofNat 64 k)
      (same : u.mem = s.mem) (i : Instr) (decoded : decode (image.drop k) = some i) :
      fetch base u = some i := by
    unfold fetch
    rw [same, img, loc]
    have cancel : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by bv_omega
    rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have off (k : Nat) (small : k ≤ 8) : addOffset anti + addWidth anti + k ≤ 425 := by
    cases anti <;> simp [addOffset, addWidth] <;> omega
  have f0 := fetchAt s (addOffset anti) (by cases anti <;> decide) pc rfl iadd (by cases anti <;> decide)
  have f1 := fetchAt a _ (off 0 (by decide)) rfl rfl ijb (by cases anti <;> decide)
  have f2 := fetchAt b _ (off 2 (by decide)) rfl rfl icmp (by cases anti <;> decide)
  have f3 := fetchAt c _ (off 6 (by decide)) rfl rfl ijne (by cases anti <;> decide)
  have f4 := fetchAt ac _ (off 8 (by decide)) rfl rfl iclamp (by cases anti <;> decide)
  have f5 := fetchAt cc _ (off 8 (by decide)) rfl rfl iclamp (by cases anti <;> decide)
  have one (u v t : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have ref : deadline origin period.toNat = if carry ∨ sum = unset then latest else sum :=
    deadline_checked _ _
  by_cases overflow : carry
  · have run := one s a (fresh ac) iadd live f0 ha <| one a ac (fresh ac) ijb live f1 (hac overflow) <|
      one ac (fresh ac) (fresh ac) iclamp live f4 (hclamp live rfl rfl) (.done _)
    refine ⟨_, _, run, (by change 3 ≤ 5; decide), rfl, live, ?_, rfl, rfl, ?_⟩
    rw [show deadline origin period.toNat = latest from ref.trans (if_pos (Or.inl overflow))]
    · unfold clampSchedule
      rw [if_pos overflow]
      cases anti <;> simp [observe,
        Quic.PTOPeriod.X86_64.observe, pc, iadd, a, ac, addOffset, originAddress, spaceSentOffset, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, ijb, icmp, ijne, iclamp]
  · by_cases hit : sum = unset
    · have run := one s a (fresh cc) iadd live f0 ha <| one a b (fresh cc) ijb live f1 (hb overflow) <|
        one b c (fresh cc) icmp live f2 hc <| one c cc (fresh cc) ijne live f3 (hcc hit) <|
        one cc (fresh cc) (fresh cc) iclamp live f5 (hclamp live rfl rfl) (.done _)
      refine ⟨_, _, run, (by change 5 ≤ 5; decide), rfl, live, ?_, rfl, rfl, ?_⟩
      rw [show deadline origin period.toNat = latest from ref.trans (if_pos (Or.inr hit))]
      · unfold clampSchedule
        rw [if_neg overflow, if_pos hit]
        cases anti <;> simp [observe,
          Quic.PTOPeriod.X86_64.observe, pc, iadd, a, b, c, cc, addOffset, originAddress, spaceSentOffset, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, ijb, icmp, ijne, iclamp]
    · have run := one s a valid iadd live f0 ha <| one a b valid ijb live f1 (hb overflow) <|
        one b c valid icmp live f2 hc <| one c valid valid ijne live f3 (hvalid hit) (.done _)
      refine ⟨_, _, run, (by change 4 ≤ 5; decide), rfl, live, ?_, rfl, rfl, ?_⟩
      rw [show deadline origin period.toNat = sum from ref.trans (if_neg (fun h => h.elim overflow hit))]

      · unfold clampSchedule
        rw [if_neg overflow, if_neg hit]
        cases anti <;> simp [observe,
          Quic.PTOPeriod.X86_64.observe, pc, iadd, a, b, c, addOffset, originAddress, spaceSentOffset, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, ijb, icmp, ijne, iclamp]

theorem deadline_equal : DeadlineExpected := by
  intro base anti s live pc img clampTarget doneTarget
  obtain ⟨trace, t, run, timing, pc, alive, regs, mem, _, _⟩ := deadline_with_ambient base anti s live pc img clampTarget doneTarget
  exact ⟨trace, t, run, timing, pc, alive, regs, mem⟩

end Quic.SetLossTimer.RFC9002.X86_64
