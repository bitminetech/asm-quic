import Expected.QuicSetLossTimerRFCX86_64LoopControl
import Expected.QuicSetLossTimerRFCX86_64ProbeGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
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

theorem probe_gate_schedule_equal : ProbeGateScheduleExpected := by
  intro base s live pc img enterProbe skipProbe
  have pc122 : s.rip = base + 187 := pc
  let selected := spaceAddress s
  let flight := s.mem.readSize .q (selected + spaceFlightOffset)
  let flags := s.mem.readSize .q (s.regs.rbx + flagsOffset)
  let a : Cpu := {s with rip := base + 192, regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp + 8)}}
  let b : Cpu := {a with rip := base + 196, regs := {s.regs with rax := selected}}
  let c : Cpu := {b with rip := base + 199, regs := {b.regs with r13 := selected}}
  let d : Cpu := {c with rip := base + 207, flags := Flags.sub .q flight 0 c.flags}
  let f : Cpu := {d with rip := base + 209}
  let g : Cpu := {f with rip := base + 213, flags := Flags.sub .q s.regs.rbp 2 f.flags}
  let h : Cpu := {g with rip := base + 215}
  let j : Cpu := {h with
    rip := base + 223
    flags := Flags.logic .q (flags &&& 8) h.undefBit.1 h.flags
    oracle := h.undefBit.2.oracle}
  let exitAt (u : Cpu) (yes : Bool) : Cpu := {u with rip := base + if yes then 225 else 295}
  let i0 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  let i1 : Instr := ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  let i2 : Instr := ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩
  let i3 : Instr := ⟨.bin .cmp .q (.mem {base := some .r13, disp := 488}) (.imm 0), 8⟩
  let i4 : Instr := ⟨.jcc .e 86, 2⟩
  let i5 : Instr := ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  let i6 : Instr := ⟨.jcc .ne 10, 2⟩
  let i7 : Instr := ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  let i8 : Instr := ⟨.jcc .e 70, 2⟩
  have ha : step i0 s = a := by
    simp [i0, a, pc122, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.addr, Ea.offset, BitVec.add_assoc]
  have hb : step i1 a = b := by
    simp [i1, a, b, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, Ea.offset, Scale.toVal, selected, spaceAddress, BitVec.add_assoc]
  have hc : step i2 b = c := by
    simp [i2, b, c, a, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.writeView, BitVec.add_assoc]
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have hd : step i3 c = d := by
    simp [i3, a, b, c, d, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, Ea.addr, Ea.offset, BitVec.add_assoc, flight, spaceFlightOffset]
  have hg : step i5 f = g := by
    simp [i5, a, b, c, d, f, g, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, BitVec.add_assoc]
  have hj : step i7 h = j := by
    simp [i7, a, b, c, d, f, g, h, j, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, Ea.addr, Ea.offset, BitVec.add_assoc, flags, flagsOffset, Cpu.undefBit]
  have empty : d.flags.zf = (flight == 0#64) := zeroFlag _ _ _
  have app : g.flags.zf = (s.regs.rbp == 2#64) := zeroFlag _ _ _
  have noConfirm : j.flags.zf = !handshakeBit flags := by
    change (Flags.logic .q (flags &&& 8) _ _).zf = _
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.not_eq_true']
    change (flags &&& 8#64 &&& 0xffffffffffffffff#64) = 0#64 ↔ _
    rw [ones]
    exact handshakeMasked flags
  have testFlight (noneLeft : flight = 0#64) : step i4 d = exitAt d false := by
    have condition : Cc.eval .e d.flags = true := by simp [Cc.eval, empty, noneLeft]
    have loc : d.rip + 2#64 + 86#64 = base + 295 := by
      change base + 207#64 + 2#64 + 86#64 = _
      simp only [BitVec.add_assoc]
      rfl
    have cap : canonical (d.rip + 2#64 + 86#64) = true := by rw [loc]; exact skipProbe
    exact (jumpTaken d .e 86#64 live condition cap).trans (by rw [loc]; rfl)
  have hasFlight (nonempty : flight ≠ 0#64) : step i4 d = f := by
    have condition : Cc.eval .e d.flags = false := by simp [Cc.eval, empty, nonempty]
    exact (jumpSkipped d .e 86 live condition).trans (by
      have loc : d.rip + 2#64 = base + 209 := by
        change base + 207#64 + 2#64 = _
        simp only [BitVec.add_assoc]
        rfl
      rw [loc] <;> rfl)
  have notApp (other : s.regs.rbp ≠ 2#64) : step i6 g = exitAt g true := by
    have condition : Cc.eval .ne g.flags = true := by simp [Cc.eval, app, other]
    have loc : g.rip + 2#64 + 10#64 = base + 225 := by
      change base + 213#64 + 2#64 + 10#64 = _
      simp only [BitVec.add_assoc]
      rfl
    have cap : canonical (g.rip + 2#64 + 10#64) = true := by rw [loc]; exact enterProbe
    exact (jumpTaken g .ne 10#64 live condition cap).trans (by rw [loc]; rfl)
  have isApp (application : s.regs.rbp = 2#64) : step i6 g = h := by
    have condition : Cc.eval .ne g.flags = false := by simp [Cc.eval, app, application]
    exact (jumpSkipped g .ne 10 live condition).trans (by
      have loc : g.rip + 2#64 = base + 215 := by
        change base + 213#64 + 2#64 = _
        simp only [BitVec.add_assoc]
        rfl
      rw [loc] <;> rfl)
  have waitApp (wait : handshakeBit flags = false) : step i8 j = exitAt j false := by
    have condition : Cc.eval .e j.flags = true := by simp [Cc.eval, noConfirm, wait]
    have loc : j.rip + 2#64 + 70#64 = base + 295 := by
      change base + 223#64 + 2#64 + 70#64 = _
      simp only [BitVec.add_assoc]
      rfl
    have cap : canonical (j.rip + 2#64 + 70#64) = true := by rw [loc]; exact skipProbe
    exact (jumpTaken j .e 70#64 live condition cap).trans (by rw [loc]; rfl)
  have readyApp (ready : handshakeBit flags = true) : step i8 j = exitAt j true := by
    have condition : Cc.eval .e j.flags = false := by simp [Cc.eval, noConfirm, ready]
    exact (jumpSkipped j .e 70 live condition).trans (by
      have loc : j.rip + 2#64 = base + 225 := by
        change base + 223#64 + 2#64 = _
        simp only [BitVec.add_assoc]
        rfl
      rw [loc] <;> rfl)
  have f0 := fetchOffset base s 187 i0 (by decide) pc122 img (by decide)
  have f1 := fetchOffset base a 192 i1 (by decide) rfl img (by decide)
  have f2 := fetchOffset base b 196 i2 (by decide) rfl img (by decide)
  have f3 := fetchOffset base c 199 i3 (by decide) rfl img (by decide)
  have f4 := fetchOffset base d 207 i4 (by decide) rfl img (by decide)
  have f5 := fetchOffset base f 209 i5 (by decide) rfl img (by decide)
  have f6 := fetchOffset base g 213 i6 (by decide) rfl img (by decide)
  have f7 := fetchOffset base h 215 i7 (by decide) rfl img (by decide)
  have f8 := fetchOffset base j 223 i8 (by decide) rfl img (by decide)
  have one (u v t : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have first {t : Cpu} {trace : List Event} (tail : Fetched base d trace t) :=
    one s a t i0 live f0 ha <| one a b t i1 live f1 hb <| one b c t i2 live f2 hc <|
      one c d t i3 live f3 hd tail
  by_cases noFlight : flight = 0#64
  · let t := exitAt d false
    have run := first (one d t t i4 live f4 (testFlight noFlight) (.done t))
    have blocked : ¬eligible s := fun e => e.1 noFlight
    have loc : t.rip = base + (if eligible s then 225 else 295) := by rw [if_neg blocked]; rfl
    refine ⟨t, ?_, ?_, loc, live, rfl, rfl, rfl⟩
    · rw [publicProbeGate, if_pos (show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) = 0#64 from noFlight)]
      simpa [observe, Quic.PTOPeriod.X86_64.observe, pc122,
        i0, i1, i2, i3, i4, i5, i6, i7, i8, a, b, c, d, f, g, h, j, selected,
        Ea.addr, Ea.offset, Regs.get, spaceFlightOffset, flagsOffset] using run
    · simp [publicProbeGate, show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) = 0#64 from noFlight]
  · have through {t : Cpu} {trace : List Event} (tail : Fetched base g trace t) :=
      first (one d f t i4 live f4 (hasFlight noFlight) (one f g t i5 live f5 hg tail))
    by_cases application : s.regs.rbp = 2#64
    · have pass {t : Cpu} {trace : List Event} (tail : Fetched base j trace t) :=
        through (one g h t i6 live f6 (isApp application) (one h j t i7 live f7 hj tail))
      by_cases checked : handshakeBit flags = true
      · have allowed : eligible s := ⟨noFlight, Or.inr checked⟩
        let t := exitAt j true
        have run := pass (one j t t i8 live f8 (readyApp checked) (.done t))
        have loc : t.rip = base + (if eligible s then 225 else 295) := by
          rw [if_pos allowed]
          rfl
        refine ⟨t, ?_, ?_, loc, live, rfl, rfl, rfl⟩
        · rw [publicProbeGate, if_neg (show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) ≠ 0#64 from noFlight), if_pos application]
          simpa [observe, Quic.PTOPeriod.X86_64.observe, pc122,
        i0, i1, i2, i3, i4, i5, i6, i7, i8, a, b, c, d, f, g, h, j, selected,
        Ea.addr, Ea.offset, Regs.get, spaceFlightOffset, flagsOffset] using run
        · simp [publicProbeGate, show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) ≠ 0#64 from noFlight,
            application]
      · have blocked : ¬eligible s := fun e => e.2.elim (fun h => h application) checked
        have waiting : handshakeBit flags = false := Bool.eq_false_iff.mpr checked
        let t := exitAt j false
        have run := pass (one j t t i8 live f8 (waitApp waiting) (.done t))
        have loc : t.rip = base + (if eligible s then 225 else 295) := by
          rw [if_neg blocked]
          rfl
        refine ⟨t, ?_, ?_, loc, live, rfl, rfl, rfl⟩
        · rw [publicProbeGate, if_neg (show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) ≠ 0#64 from noFlight), if_pos application]
          simpa [observe, Quic.PTOPeriod.X86_64.observe, pc122,
        i0, i1, i2, i3, i4, i5, i6, i7, i8, a, b, c, d, f, g, h, j, selected,
        Ea.addr, Ea.offset, Regs.get, spaceFlightOffset, flagsOffset] using run
        · simp [publicProbeGate, show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) ≠ 0#64 from noFlight,
            application]
    · have allowed : eligible s := ⟨noFlight, Or.inl application⟩
      let t := exitAt g true
      have run := through (one g t t i6 live f6 (notApp application) (.done t))
      have loc : t.rip = base + (if eligible s then 225 else 295) := by
        rw [if_pos allowed]
        rfl
      refine ⟨t, ?_, ?_, loc, live, rfl, rfl, rfl⟩
      · rw [publicProbeGate, if_neg (show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) ≠ 0#64 from noFlight), if_neg application]
        simpa [observe, Quic.PTOPeriod.X86_64.observe, pc122,
        i0, i1, i2, i3, i4, i5, i6, i7, i8, a, b, c, d, f, g, h, j, selected,
        Ea.addr, Ea.offset, Regs.get, spaceFlightOffset, flagsOffset] using run
      · simp [publicProbeGate, show s.mem.readSize .q (spaceAddress s + spaceFlightOffset) ≠ 0#64 from noFlight,
          application]

theorem probe_gate_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base true 21 → memoryImage base s.mem = image →
    canonical (base + 225) = true → canonical (base + 295) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length ≤ 9 ∧
      t.rip = base + (if eligible s then 225 else 295) ∧ t.ms = none ∧
      t.regs = {s.regs with rax := spaceAddress s, r13 := spaceAddress s} ∧ t.mem = s.mem ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img enterProbe skipProbe
  obtain ⟨t, run, rest⟩ := probe_gate_schedule_equal base s live pc img enterProbe skipProbe
  exact ⟨_, t, run, rest⟩

theorem probe_gate_equal : ProbeGateExpected := by
  intro base s live pc img enterProbe skipProbe
  obtain ⟨trace, t, run, timing, pc, alive, regs, mem, _⟩ := probe_gate_with_ambient base s live pc img enterProbe skipProbe
  exact ⟨trace, t, run, timing, pc, alive, regs, mem⟩

end Quic.SetLossTimer.RFC9002.X86_64
