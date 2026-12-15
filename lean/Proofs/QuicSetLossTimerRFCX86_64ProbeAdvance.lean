import Expected.QuicSetLossTimerRFCX86_64LoopControl
import Expected.QuicSetLossTimerRFCX86_64ProbeAdvance

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event)

set_option maxRecDepth 4096

private theorem fetchOffset (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (h : off < 2^64) (pc : s.rip = base + BitVec.ofNat 64 off)
    (loaded : memoryImage base s.mem = image) (exactInstr : decode (image.drop off) = some i) :
    fetch base s = some i := by
  unfold fetch
  rw [loaded, pc]
  have cancels : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancels, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem jumpTaken (s : Cpu) (cc : Cc) (disp : Val) (len : Nat) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc cc disp, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem jumpSkipped (s : Cpu) (cc : Cc) (disp : Val) (len : Nat) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

theorem probe_advance_schedule_equal : ProbeAdvanceScheduleExpected := by
  intro base pick s live pc img cap230 cap101
  let improved := s.regs.rax.toNat < s.regs.r12.toNat
  let index := s.regs.rbp + 1
  let repeatLoop := index.toNat < 3
  let a : Cpu := {s with rip := base + 290, flags := Flags.sub .q s.regs.rax s.regs.r12 s.flags}
  let b : Cpu := {a with rip := base + 292}
  let c : Cpu := {s with
    rip := base + 295
    flags := if pick then a.flags else s.flags
    regs := {s.regs with r12 := if pick then earlier s.regs.rax s.regs.r12 else s.regs.r12}}
  let d : Cpu := {c with
    rip := base + 298
    regs := {c.regs with rbp := index}
    flags := Flags.inc .q s.regs.rbp c.flags}
  let e : Cpu := {d with rip := base + 302, flags := Flags.sub .q index 3 d.flags}
  let t : Cpu := {e with rip := base + if repeatLoop then 166 else 308}
  let icmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩
  let ijae : Instr := ⟨.jcc .ae 3, 2⟩
  let imov : Instr := ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  let iinc : Instr := ⟨.un .inc .q (.reg .rbp), 3⟩
  let ilim : Instr := ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩
  let ijb : Instr := ⟨.jcc .b (-142), 6⟩
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have ha (chosen : pick = true) : step icmp s = a := by
    simp [icmp, a, pc, chosen, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, BitVec.add_assoc]
  have carryA : a.flags.cf = decide improved := by
    simp [a, improved, Flags.sub, Flags.subCF, Value.uval, Size.mask, Value.trunc, ones]
  have carryE : e.flags.cf = decide repeatLoop := by
    simp [e, repeatLoop, Flags.sub, Flags.subCF, Value.uval, Size.mask, Value.trunc, ones]
  have land230 : a.rip + 2#64 + 3 = base + 295 := by
    simp only [a, BitVec.add_assoc]
    rfl
  have land101 : e.rip + 6#64 + (-142) = base + 166 := by
    simp only [e, BitVec.add_assoc]
    rfl
  have hb (better : improved) : step ijae a = b := by
    have ae : Cc.eval .ae a.flags = false := by simp [Cc.eval, carryA, better]
    refine (jumpSkipped a .ae 3 2 live ae).trans ?_
    simp only [a, b, BitVec.add_assoc]
    rfl
  have hc (chosen : pick = true) (better : improved) : step imov b = c := by
    have lt : s.regs.rax.toNat < s.regs.r12.toNat := better
    simp [imov, a, b, c, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, earlier, chosen, lt, BitVec.add_assoc]
  have hac (chosen : pick = true) (worse : ¬improved) : step ijae a = c := by
    have ae : Cc.eval .ae a.flags = true := by simp [Cc.eval, carryA, worse]
    have canon : canonical (a.rip + 2#64 + 3) = true := by
      rw [land230, cap230]
    have lt : ¬s.regs.rax.toNat < s.regs.r12.toNat := worse
    refine (jumpTaken a .ae 3 2 live ae canon).trans ?_
    rw [land230]
    simp [a, c, earlier, chosen, lt]
  have hd : step iinc c = d := by
    simp [iinc, c, d, index, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Flags.addResult, Size.mask, ones, BitVec.add_assoc]
  have he : step ilim d = e := by
    simp [ilim, a, c, d, e, index, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, BitVec.add_assoc]
  have ht : step ijb e = t := by
    by_cases again : repeatLoop
    · have test : Cc.eval .b e.flags = true := by simp [Cc.eval, carryE, again]
      have canon : canonical (e.rip + 6#64 + (-142)) = true := by rw [land101, cap101]
      refine (jumpTaken e .b (-142) 6 live test canon).trans ?_
      rw [land101]
      simp [t, again]
    · have test : Cc.eval .b e.flags = false := by simp [Cc.eval, carryE, again]
      change step ⟨.jcc .b (-142), 6⟩ e = t
      rw [jumpSkipped e .b (-142) 6 (show e.ms = none from live) test]
      simp [t, e, again, BitVec.add_assoc]
  have fa (chosen : pick = true) := fetchOffset base s 287 icmp (by decide)
    (by rw [pc]; simp [chosen]) img (by decide)
  have fb := fetchOffset base a 290 ijae (by decide) rfl img (by decide)
  have fc := fetchOffset base b 292 imov (by decide) rfl img (by decide)
  have fd := fetchOffset base c 295 iinc (by decide) rfl img (by decide)
  have fe := fetchOffset base d 298 ilim (by decide) rfl img (by decide)
  have ff := fetchOffset base e 302 ijb (by decide) rfl img (by decide)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have ambient : Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
    cases pick <;> rfl
  have suffix := one c d iinc live fd hd <| one d e ilim live fe he <|
    one e t ijb live ff ht (.done t)
  by_cases chosen : pick = true
  · by_cases better : improved
    · have full := one s a icmp live (fa chosen) (ha chosen) <| one a b ijae live fb (hb better) <|
        one b c imov live fc (hc chosen better) suffix
      refine ⟨t, ?_, ?_, rfl, live, rfl, rfl, ambient⟩
      · simpa [publicProbeAdvance, chosen, pc, observe, Quic.PTOPeriod.X86_64.observe,
          icmp, ijae, imov, iinc, ilim, ijb, a, b, c, d, e, show s.regs.rax.toNat < s.regs.r12.toNat from better] using full
      · simp [publicProbeAdvance, chosen, show s.regs.rax.toNat < s.regs.r12.toNat from better]
    · have full := one s a icmp live (fa chosen) (ha chosen) <| one a c ijae live fb (hac chosen better) suffix
      refine ⟨t, ?_, ?_, rfl, live, rfl, rfl, ambient⟩
      · simpa [publicProbeAdvance, chosen, pc, observe, Quic.PTOPeriod.X86_64.observe,
          icmp, ijae, imov, iinc, ilim, ijb, a, b, c, d, e, show ¬s.regs.rax.toNat < s.regs.r12.toNat from better] using full
      · simp [publicProbeAdvance, chosen, show ¬ s.regs.rax.toNat < s.regs.r12.toNat from better]
  · have fromSkip : c = s := by
      have loc : s.rip = base + 295 := by rw [pc]; simp [chosen]
      simp only [c, chosen]
      rw [← loc]
      cases s
      rfl
    have full : Fetched base s _ t := fromSkip ▸ suffix
    refine ⟨t, ?_, ?_, rfl, live, rfl, rfl, ambient⟩
    · simpa [publicProbeAdvance, chosen, pc, observe, Quic.PTOPeriod.X86_64.observe,
          icmp, ijae, imov, iinc, ilim, ijb, a, b, c, d, e] using full
    · simp [publicProbeAdvance, chosen]

theorem probe_advance_with_ambient :
  ∀ (base : Val) (pick : Bool) (s : Cpu),
    s.ms = none → s.rip = base + (if pick then 287 else 295) → memoryImage base s.mem = image →
    canonical (base + 295) = true → canonical (base + 166) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 6 ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 166 else 308) ∧ t.ms = none ∧
      t.regs = {s.regs with
        rbp := s.regs.rbp + 1
        r12 := if pick then earlier s.regs.rax s.regs.r12 else s.regs.r12} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base pick s live pc img cap230 cap101
  obtain ⟨t, run, rest⟩ := probe_advance_schedule_equal base pick s live pc img cap230 cap101
  exact ⟨_, t, run, rest⟩

theorem probe_advance_equal : ProbeAdvanceExpected := by
  intro base pick s live pc img cap230 cap101
  obtain ⟨trace, t, run, timing, pc, alive, regs, mem, _⟩ := probe_advance_with_ambient base pick s live pc img cap230 cap101
  exact ⟨trace, t, run, timing, pc, alive, regs, mem⟩

end Quic.SetLossTimer.RFC9002.X86_64
