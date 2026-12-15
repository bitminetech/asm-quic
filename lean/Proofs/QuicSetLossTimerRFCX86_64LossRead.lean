import Expected.QuicSetLossTimerRFCX86_64LossSchedule
import Expected.QuicSetLossTimerRFCX86_64LossRead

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

theorem loss_read_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base false 21 → memoryImage base s.mem = image →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base + 48, some (s.regs.rsp + 8, 8), none), (base + 53, none, none),
        (base + 57, some (spaceAddress s + spaceLossOffset, 8), none)] ∧
      t.rip = base + 61 ∧ t.ms = none ∧
      t.regs = {s.regs with
        rax := spaceAddress s
        rcx := s.mem.readSize .q (spaceAddress s + spaceLossOffset)} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img
  have pc48 : s.rip = base + 48 := pc
  let a : Cpu := {s with
    rip := base + 53
    regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp + 8)}}
  let b : Cpu := {a with rip := base + 57, regs := {s.regs with rax := spaceAddress s}}
  let t : Cpu := {b with
    rip := base + 61
    regs := {b.regs with rcx := s.mem.readSize .q (spaceAddress s + spaceLossOffset)}}
  let i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  let i1 : Instr := ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  let i2 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩
  have ha : step i0 s = a := by
    simp [i0, a, pc48, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.addr, Ea.offset, BitVec.add_assoc]
  have hb : step i1 a = b := by
    simp [i1, a, b, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.offset, Scale.toVal, spaceAddress, BitVec.add_assoc]
  have ht : step i2 b = t := by
    simp [i2, a, b, t, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.addr, Ea.offset, spaceLossOffset, BitVec.add_assoc]
  have f0 := fetchOffset base s 48 i0 (by decide) pc48 img (by decide)
  have f1 := fetchOffset base a 53 i1 (by decide) rfl img (by decide)
  have f2 := fetchOffset base b 57 i2 (by decide) rfl img (by decide)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have run := one s a i0 live f0 ha <| one a b i1 live f1 hb <| one b t i2 live f2 ht (.done t)
  refine ⟨_, t, run, ?_, rfl, live, rfl, rfl, rfl⟩
  simp [observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get,
    i0, i1, i2, a, b, pc48, spaceLossOffset]

theorem loss_read_equal : LossReadExpected := by
  intro base s live pc img
  obtain ⟨trace, t, run, obs, loc, alive, regs, mem, _⟩ := loss_read_with_ambient base s live pc img
  exact ⟨trace, t, run, obs, loc, alive, regs, mem⟩

private theorem jumpTaken (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 2#64 + disp) = true) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64 + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

private theorem jumpSkipped (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

theorem loss_advance_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 61 → memoryImage base s.mem = image →
    canonical (base + 69) = true → canonical (base + 27) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = ([(base + 61, none, none), (base + 64, none, none)] ++
        (if s.regs.rcx.toNat < s.regs.r12.toNat then [(base + 66, none, none)] else []) ++
        [(base + 69, none, none), (base + 72, none, none), (base + 76, none, none)]) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs = {s.regs with rbp := s.regs.rbp + 1, r12 := earlier s.regs.rcx s.regs.r12} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img cap69 cap27
  let improved := s.regs.rcx.toNat < s.regs.r12.toNat
  let index := s.regs.rbp + 1
  let repeatLoop := index.toNat < 3
  let a : Cpu := {s with rip := base + 64, flags := Flags.sub .q s.regs.rcx s.regs.r12 s.flags}
  let b : Cpu := {a with rip := base + 66}
  let c : Cpu := {a with rip := base + 69, regs := {s.regs with r12 := earlier s.regs.rcx s.regs.r12}}
  let d : Cpu := {c with
    rip := base + 72
    regs := {c.regs with rbp := index}
    flags := Flags.inc .q s.regs.rbp c.flags}
  let e : Cpu := {d with rip := base + 76, flags := Flags.sub .q index 3 d.flags}
  let t : Cpu := {e with rip := base + if repeatLoop then 27 else 78}
  let icmp : Instr := ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
  let ijae : Instr := ⟨.jcc .ae 3, 2⟩
  let imov : Instr := ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  let iinc : Instr := ⟨.un .inc .q (.reg .rbp), 3⟩
  let ilim : Instr := ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩
  let ijb : Instr := ⟨.jcc .b (-51), 2⟩
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have ha : step icmp s = a := by
    simp [icmp, a, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, BitVec.add_assoc]
  have carryA : a.flags.cf = decide improved := by
    simp [a, improved, Flags.sub, Flags.subCF, Value.uval, Size.mask, Value.trunc, ones]
  have carryE : e.flags.cf = decide repeatLoop := by
    simp [e, repeatLoop, Flags.sub, Flags.subCF, Value.uval, Size.mask, Value.trunc, ones]
  have land69 : a.rip + 2#64 + 3 = base + 69 := by
    simp only [a, BitVec.add_assoc]
    rfl
  have land27 : e.rip + 2#64 + (-51) = base + 27 := by
    simp only [e, BitVec.add_assoc]
    rfl
  have hb (better : improved) : step ijae a = b := by
    have ae : Cc.eval .ae a.flags = false := by simp [Cc.eval, carryA, better]
    refine (jumpSkipped a .ae 3 live ae).trans ?_
    simp only [a, b, BitVec.add_assoc]
    rfl
  have hc (better : improved) : step imov b = c := by
    have lt : s.regs.rcx.toNat < s.regs.r12.toNat := better
    simp [imov, a, b, c, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, earlier, lt, BitVec.add_assoc]
  have hac (worse : ¬improved) : step ijae a = c := by
    have ae : Cc.eval .ae a.flags = true := by simp [Cc.eval, carryA, worse]
    have canon : canonical (a.rip + 2#64 + 3) = true := by
      rw [land69, cap69]
    have lt : ¬s.regs.rcx.toNat < s.regs.r12.toNat := worse
    refine (jumpTaken a .ae 3 live ae canon).trans ?_
    rw [land69]
    simp [a, c, earlier, lt]
  have hd : step iinc c = d := by
    simp [iinc, a, c, d, index, step, Cpu.stopped, live, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Flags.addResult, Size.mask, ones, BitVec.add_assoc]
  have he : step ilim d = e := by
    simp [ilim, a, c, d, e, index, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, BitVec.add_assoc]
  have ht : step ijb e = t := by
    by_cases again : repeatLoop
    · have test : Cc.eval .b e.flags = true := by simp [Cc.eval, carryE, again]
      have canon : canonical (e.rip + 2#64 + (-51)) = true := by rw [land27, cap27]
      refine (jumpTaken e .b (-51) live test canon).trans ?_
      rw [land27]
      simp [t, again]
    · have test : Cc.eval .b e.flags = false := by simp [Cc.eval, carryE, again]
      change step ⟨.jcc .b (-51), 2⟩ e = t
      rw [jumpSkipped e .b (-51) (show e.ms = none from live) test]
      simp [t, e, again, BitVec.add_assoc]
  have fa := fetchOffset base s 61 icmp (by decide) pc img (by decide)
  have fb := fetchOffset base a 64 ijae (by decide) rfl img (by decide)
  have fc := fetchOffset base b 66 imov (by decide) rfl img (by decide)
  have fd := fetchOffset base c 69 iinc (by decide) rfl img (by decide)
  have fe := fetchOffset base d 72 ilim (by decide) rfl img (by decide)
  have ff := fetchOffset base e 76 ijb (by decide) rfl img (by decide)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have suffix := one c d iinc live fd hd <| one d e ilim live fe he <|
    one e t ijb live ff ht (.done t)
  by_cases better : improved
  · have full := one s a icmp live fa ha <| one a b ijae live fb (hb better) <|
      one b c imov live fc (hc better) suffix
    refine ⟨_, t, full, ?_, rfl, live, rfl, rfl, rfl⟩
    simp [icmp, ijae, imov, iinc, ilim, ijb, observe, Quic.PTOPeriod.X86_64.observe,
      pc, a, b, c, d, e, show s.regs.rcx.toNat < s.regs.r12.toNat from better]
  · have full := one s a icmp live fa ha <| one a c ijae live fb (hac better) suffix
    refine ⟨_, t, full, ?_, rfl, live, rfl, rfl, rfl⟩
    simp [icmp, ijae, iinc, ilim, ijb, observe, Quic.PTOPeriod.X86_64.observe,
      pc, a, c, d, e, show ¬s.regs.rcx.toNat < s.regs.r12.toNat from better]

theorem loss_advance_equal : LossAdvanceExpected := by
  intro base s live pc img take again
  obtain ⟨trace, t, run, obs, loc, alive, regs, mem, _⟩ := loss_advance_with_ambient base s live pc img take again
  exact ⟨trace, t, run, obs, loc, alive, regs, mem⟩

private theorem append {base : Val} {s u t : Cpu} {a b : List Event}
    (first : Fetched base s a u) (last : Fetched base u b t) : Fetched base s (a ++ b) t := by
  induction first with
  | done => exact last
  | next live fetched _ ih => exact .next live fetched (ih last)

theorem loss_tail_schedule_equal : LossTailScheduleExpected := by
  intro base s live pc img cap69 cap27
  let loss := s.mem.readSize .q (spaceAddress s + spaceLossOffset)
  obtain ⟨head, u, headRun, headTrace, uPc, uLive, uRegs, uMem, uAmbient⟩ := loss_read_with_ambient base s live pc img
  have uImg : memoryImage base u.mem = image := by rw [uMem]; exact img
  obtain ⟨tail, t, tailRun, tailTrace, tPc, tLive, tRegs, tMem, tAmbient⟩ :=
    loss_advance_with_ambient base u uLive uPc uImg cap69 cap27
  have schedule : head ++ tail = publicLossTail base s.regs.rsp (spaceAddress s + spaceLossOffset) s.regs.r12 loss := by
    rw [headTrace, tailTrace, uRegs]
    rfl
  refine ⟨t, schedule ▸ append headRun tailRun, ?_, ?_, tLive, ?_, tMem.trans uMem, tAmbient.trans uAmbient⟩
  · unfold publicLossTail
    by_cases earlier : loss.toNat < s.regs.r12.toNat
    · simp [show (s.mem.readSize .q (spaceAddress s + spaceLossOffset)).toNat < s.regs.r12.toNat from earlier]
    · simp [show ¬(s.mem.readSize .q (spaceAddress s + spaceLossOffset)).toNat < s.regs.r12.toNat from earlier]
  · rw [tPc, uRegs]
  · rw [tRegs, uRegs]

theorem loss_tail_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base false 21 → memoryImage base s.mem = image →
    canonical (base + 69) = true → canonical (base + 27) = true →
    let loss := s.mem.readSize .q (spaceAddress s + spaceLossOffset)
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace.length = (if loss.toNat < s.regs.r12.toNat then 9 else 8) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs = {s.regs with
        rax := spaceAddress s
        rcx := loss
        rbp := s.regs.rbp + 1
        r12 := earlier loss s.regs.r12} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img branch again
  obtain ⟨t, run, rest⟩ := loss_tail_schedule_equal base s live pc img branch again
  exact ⟨_, t, run, rest⟩

theorem loss_tail_equal : LossTailExpected := by
  intro base s live pc img take again
  obtain ⟨trace, t, run, obs, loc, alive, regs, mem, _⟩ := loss_tail_with_ambient base s live pc img take again
  exact ⟨trace, t, run, obs, loc, alive, regs, mem⟩

end Quic.SetLossTimer.RFC9002.X86_64
