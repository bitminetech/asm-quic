import Expected.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.SetLossTimer.X86_64 (observe)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem fetchOffset (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (h : off < 2^64) (pc : s.rip = base + BitVec.ofNat 64 off)
    (loaded : memoryImage base s.mem = image) (exactInstr : decode (image.drop off) = some i) :
    fetch base s = some i := by
  unfold fetch
  rw [loaded, pc]
  have cancels : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by bv_omega
  rwa [cancels, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem jumpTaken (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = true) (target : canonical (s.rip + 2#64 + disp) = true) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64 + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]

theorem jumpSkipped (s : Cpu) (cc : Cc) (disp : Val) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, 2⟩ s = {s with rip := s.rip + 2#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

theorem zeroFlag (a b : Val) (f : Flags) :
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


theorem anti_gate_equal : AntiGateExpected := by
  intro base s live pc img commit
  let stop (u : Cpu) : Cpu := {u with rip := base + 422}
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have one (u v t : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have bail (u : Cpu) (disp : Val) (alive : u.ms = none) (cond : Cc.eval .ne u.flags = true)
      (loc : u.rip + 2#64 + disp = base + 422) :
      step ⟨.jcc .ne disp, 2⟩ u = stop u :=
    (jumpTaken u .ne disp alive cond (loc.symm ▸ commit)).trans (by rw [loc])
  have pass (u : Cpu) (disp dest : Val) (alive : u.ms = none) (cond : Cc.eval .ne u.flags = false)
      (loc : u.rip + 2#64 = dest) :
      step ⟨.jcc .ne disp, 2⟩ u = {u with rip := dest} :=
    (jumpSkipped u .ne disp alive cond).trans (by rw [loc])
  have logicZero (a : Val) (af : Bool) (f : Flags) :
      (Flags.logic .q a af f).zf = (a == 0) := by
    simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, ones]
  let v0 : Cpu := {s with rip := base + 312, flags := Flags.sub .q (s.regs.r12) (-1) s.flags}
  let p0 : Cpu := {v0 with rip := base + 314}
  let cmp0 : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  let branch0 : Instr := ⟨.jcc .ne 108, 2⟩
  have exec0 : step cmp0 s = v0 := by
    simp [cmp0, v0, pc, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get,
      Cpu.getReg, Value.trunc, Size.mask, ones, Ea.addr, Ea.offset, Cpu.undefBit, BitVec.add_assoc]
  have fcmp0 := fetchOffset base s 308 cmp0 (by decide) pc img (by decide)
  have fbranch0 := fetchOffset base v0 312 branch0 (by decide) rfl img (by decide)
  have flag0 : v0.flags.zf = ((s.regs.r12) == (-1)) := zeroFlag _ _ _
  let v1 : Cpu := {p0 with rip := base + 322, flags := Flags.sub .q (s.mem.readSize .q (s.regs.r13 + 488)) 0 p0.flags}
  let p1 : Cpu := {v1 with rip := base + 324}
  let cmp1 : Instr := ⟨.bin .cmp .q (.mem {base := some .r13, disp := 488}) (.imm 0), 8⟩
  let branch1 : Instr := ⟨.jcc .ne 98, 2⟩
  have exec1 : step cmp1 p0 = v1 := by
    simp [cmp1, v1, v0, p0, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get,
      Cpu.getReg, Value.trunc, Size.mask, ones, Ea.addr, Ea.offset, Cpu.undefBit, BitVec.add_assoc]
  have fcmp1 := fetchOffset base p0 314 cmp1 (by decide) rfl img (by decide)
  have fbranch1 := fetchOffset base v1 322 branch1 (by decide) rfl img (by decide)
  have flag1 : v1.flags.zf = ((s.mem.readSize .q (s.regs.r13 + 488)) == 0) := zeroFlag _ _ _
  let v2 : Cpu := {p1 with rip := base + 329, flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx + 16)) 0 p1.flags}
  let p2 : Cpu := {v2 with rip := base + 331}
  let cmp2 : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  let branch2 : Instr := ⟨.jcc .ne 91, 2⟩
  have exec2 : step cmp2 p1 = v2 := by
    simp [cmp2, v2, v0, p0, v1, p1, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get,
      Cpu.getReg, Value.trunc, Size.mask, ones, Ea.addr, Ea.offset, Cpu.undefBit, BitVec.add_assoc]
  have fcmp2 := fetchOffset base p1 324 cmp2 (by decide) rfl img (by decide)
  have fbranch2 := fetchOffset base v2 329 branch2 (by decide) rfl img (by decide)
  have flag2 : v2.flags.zf = ((s.mem.readSize .q (s.regs.rbx + 16)) == 0) := zeroFlag _ _ _
  let v3 : Cpu := {p2 with rip := base + 339, flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx + 72) &&& 8) p2.undefBit.1 p2.flags, oracle := p2.undefBit.2.oracle}
  let p3 : Cpu := {v3 with rip := base + 341}
  let cmp3 : Instr := ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  let branch3 : Instr := ⟨.jcc .ne 81, 2⟩
  have exec3 : step cmp3 p2 = v3 := by
    simp [cmp3, v3, v0, p0, v1, p1, v2, p2, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get,
      Cpu.getReg, Value.trunc, Size.mask, ones, Ea.addr, Ea.offset, Cpu.undefBit, BitVec.add_assoc]
  have fcmp3 := fetchOffset base p2 331 cmp3 (by decide) rfl img (by decide)
  have fbranch3 := fetchOffset base v3 339 branch3 (by decide) rfl img (by decide)
  have flag3 : v3.flags.zf = ((s.mem.readSize .q (s.regs.rbx + 72) &&& 8) == 0) := logicZero _ _ _
  let v4 : Cpu := {p3 with rip := base + 349, flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx + 856)) (-1) p3.flags}
  let p4 : Cpu := {v4 with rip := base + 351}
  let cmp4 : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 856}) (.imm (-1)), 8⟩
  let branch4 : Instr := ⟨.jcc .ne 71, 2⟩
  have exec4 : step cmp4 p3 = v4 := by
    simp [cmp4, v4, v0, p0, v1, p1, v2, p2, v3, p3, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get,
      Cpu.getReg, Value.trunc, Size.mask, ones, Ea.addr, Ea.offset, Cpu.undefBit, BitVec.add_assoc]
  have fcmp4 := fetchOffset base p3 341 cmp4 (by decide) rfl img (by decide)
  have fbranch4 := fetchOffset base v4 349 branch4 (by decide) rfl img (by decide)
  have flag4 : v4.flags.zf = ((s.mem.readSize .q (s.regs.rbx + 856)) == (-1)) := zeroFlag _ _ _
  by_cases missing : (s.regs.r12) = 0xffffffffffffffff#64
  · have advance0 : step branch0 v0 = p0 :=
      pass _ _ _ live (by simpa [Cc.eval, flag0] using missing)
        (by change base + 312#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
    by_cases empty : (s.mem.readSize .q (s.regs.r13 + 488#64)) = 0#64
    · have advance1 : step branch1 v1 = p1 :=
        pass _ _ _ live (by simpa [Cc.eval, flag1] using empty)
          (by change base + 322#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
      by_cases client : (s.mem.readSize .q (s.regs.rbx + 16#64)) = 0#64
      · have advance2 : step branch2 v2 = p2 :=
          pass _ _ _ live (by simpa [Cc.eval, flag2] using client)
            (by change base + 329#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
        by_cases unconfirmed : (s.mem.readSize .q (s.regs.rbx + 72#64) &&& 8#64) = 0#64
        · have advance3 : step branch3 v3 = p3 :=
            pass _ _ _ live (by simpa [Cc.eval, flag3] using unconfirmed)
              (by change base + 339#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
          by_cases noAck : (s.mem.readSize .q (s.regs.rbx + 856#64)) = 0xffffffffffffffff#64
          · have advance4 : step branch4 v4 = p4 :=
              pass _ _ _ live (by simpa [Cc.eval, flag4] using noAck)
                (by change base + 349#64 + 2#64 = _; rw [BitVec.add_assoc]; rfl)
            have yes : canProbe s := ⟨missing, empty, client, unconfirmed, noAck⟩
            rw [if_pos yes]
            refine ⟨p4, ?_, rfl, live, rfl, rfl, rfl⟩
            simpa [antiEvents, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, pc, cmp0, branch0, v0, p0, cmp1, branch1, v1, p1, cmp2, branch2, v2, p2, cmp3, branch3, v3, p3, cmp4, branch4, v4, p4, missing, empty, client, unconfirmed, noAck] using (one s _ _ cmp0 live fcmp0 exec0 (one v0 _ _ branch0 live fbranch0 advance0 (one p0 _ _ cmp1 live fcmp1 exec1 (one v1 _ _ branch1 live fbranch1 advance1 (one p1 _ _ cmp2 live fcmp2 exec2 (one v2 _ _ branch2 live fbranch2 advance2 (one p2 _ _ cmp3 live fcmp3 exec3 (one v3 _ _ branch3 live fbranch3 advance3 (one p3 _ _ cmp4 live fcmp4 exec4 (one v4 _ _ branch4 live fbranch4 advance4 (.done _)))))))))))
          · have no : ¬canProbe s := fun h => noAck h.2.2.2.2
            rw [if_neg no]
            have stopped : step branch4 v4 = stop v4 :=
              bail _ _ live (by simpa [Cc.eval, flag4] using noAck)
                (by change base + 349#64 + 2#64 + 71#64 = _; simp only [BitVec.add_assoc]; rfl)
            refine ⟨stop v4, ?_, rfl, live, rfl, rfl, rfl⟩
            simpa [antiEvents, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, pc, cmp0, branch0, v0, p0, cmp1, branch1, v1, p1, cmp2, branch2, v2, p2, cmp3, branch3, v3, p3, cmp4, branch4, v4, p4, missing, empty, client, unconfirmed, noAck] using (one s _ _ cmp0 live fcmp0 exec0 (one v0 _ _ branch0 live fbranch0 advance0 (one p0 _ _ cmp1 live fcmp1 exec1 (one v1 _ _ branch1 live fbranch1 advance1 (one p1 _ _ cmp2 live fcmp2 exec2 (one v2 _ _ branch2 live fbranch2 advance2 (one p2 _ _ cmp3 live fcmp3 exec3 (one v3 _ _ branch3 live fbranch3 advance3 (one p3 _ _ cmp4 live fcmp4 exec4 (one v4 _ _ branch4 live fbranch4 stopped (.done _)))))))))))
        · have no : ¬canProbe s := fun h => unconfirmed h.2.2.2.1
          rw [if_neg no]
          have stopped : step branch3 v3 = stop v3 :=
            bail _ _ live (by simpa [Cc.eval, flag3] using unconfirmed)
              (by change base + 339#64 + 2#64 + 81#64 = _; simp only [BitVec.add_assoc]; rfl)
          refine ⟨stop v3, ?_, rfl, live, rfl, rfl, rfl⟩
          simpa [antiEvents, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, pc, cmp0, branch0, v0, p0, cmp1, branch1, v1, p1, cmp2, branch2, v2, p2, cmp3, branch3, v3, p3, missing, empty, client, unconfirmed] using (one s _ _ cmp0 live fcmp0 exec0 (one v0 _ _ branch0 live fbranch0 advance0 (one p0 _ _ cmp1 live fcmp1 exec1 (one v1 _ _ branch1 live fbranch1 advance1 (one p1 _ _ cmp2 live fcmp2 exec2 (one v2 _ _ branch2 live fbranch2 advance2 (one p2 _ _ cmp3 live fcmp3 exec3 (one v3 _ _ branch3 live fbranch3 stopped (.done _)))))))))
      · have no : ¬canProbe s := fun h => client h.2.2.1
        rw [if_neg no]
        have stopped : step branch2 v2 = stop v2 :=
          bail _ _ live (by simpa [Cc.eval, flag2] using client)
            (by change base + 329#64 + 2#64 + 91#64 = _; simp only [BitVec.add_assoc]; rfl)
        refine ⟨stop v2, ?_, rfl, live, rfl, rfl, rfl⟩
        simpa [antiEvents, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, pc, cmp0, branch0, v0, p0, cmp1, branch1, v1, p1, cmp2, branch2, v2, p2, missing, empty, client] using (one s _ _ cmp0 live fcmp0 exec0 (one v0 _ _ branch0 live fbranch0 advance0 (one p0 _ _ cmp1 live fcmp1 exec1 (one v1 _ _ branch1 live fbranch1 advance1 (one p1 _ _ cmp2 live fcmp2 exec2 (one v2 _ _ branch2 live fbranch2 stopped (.done _)))))))
    · have no : ¬canProbe s := fun h => empty h.2.1
      rw [if_neg no]
      have stopped : step branch1 v1 = stop v1 :=
        bail _ _ live (by simpa [Cc.eval, flag1] using empty)
          (by change base + 322#64 + 2#64 + 98#64 = _; simp only [BitVec.add_assoc]; rfl)
      refine ⟨stop v1, ?_, rfl, live, rfl, rfl, rfl⟩
      simpa [antiEvents, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, pc, cmp0, branch0, v0, p0, cmp1, branch1, v1, p1, missing, empty] using (one s _ _ cmp0 live fcmp0 exec0 (one v0 _ _ branch0 live fbranch0 advance0 (one p0 _ _ cmp1 live fcmp1 exec1 (one v1 _ _ branch1 live fbranch1 stopped (.done _)))))
  · have no : ¬canProbe s := fun h => missing h.1
    rw [if_neg no]
    have stopped : step branch0 v0 = stop v0 :=
      bail _ _ live (by simpa [Cc.eval, flag0] using missing)
        (by change base + 312#64 + 2#64 + 108#64 = _; simp only [BitVec.add_assoc]; rfl)
    refine ⟨stop v0, ?_, rfl, live, rfl, rfl, rfl⟩
    simpa [antiEvents, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Cpu.getReg, pc, cmp0, branch0, v0, p0, missing] using (one s _ _ cmp0 live fcmp0 exec0 (one v0 _ _ branch0 live fbranch0 stopped (.done _)))

end Quic.SetLossTimer.RFC9002.X86_64
