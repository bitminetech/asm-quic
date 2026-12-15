import Expected.QuicSetLossTimerRFCX86_64CreditPrefix
import Proofs.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.SetLossTimer.X86_64 (observe)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem credit_prefix_equal : CreditPrefixExpected := by
  intro base s live pc img target
  let role := s.mem.readSize .q (s.regs.rbx + 16)
  let flags := s.mem.readSize .q (s.regs.rbx + 72)
  let a : Cpu := {s with rip := base + 104, flags := Flags.sub .q role 0 s.flags}
  let b : Cpu := {a with rip := base + 106}
  let c : Cpu := {b with
    rip := base + 114
    flags := Flags.logic .q (flags &&& 32) b.undefBit.1 b.flags
    oracle := b.undefBit.2.oracle}
  let index : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  let client : Instr := ⟨.jcc .e 58, 2⟩
  let tested : Instr := ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 32), 8⟩
  let allowed : Instr := ⟨.jcc .ne 48, 2⟩
  have ones (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes
  have h0 : step index s = a := by
    simp [index, a, pc, role, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, Ea.addr, Ea.offset, BitVec.add_assoc]
  have h2 : step tested b = c := by
    simp [tested, a, b, c, flags, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask,
      ones, Ea.addr, Ea.offset, BitVec.add_assoc, Cpu.undefBit]
  have z0 : a.flags.zf = (role == 0) := zeroFlag _ _ _
  have z2 : c.flags.zf = (flags &&& 32 == 0) := by
    simp [c, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, ones]
  have f0 := fetchOffset base s 99 index (by decide) pc img (by decide)
  have f1 := fetchOffset base a 104 client (by decide) rfl img (by decide)
  have f2 := fetchOffset base b 106 tested (by decide) rfl img (by decide)
  have f3 := fetchOffset base c 114 allowed (by decide) rfl img (by decide)
  have one (u v t : Cpu) (instruction : Instr) (live : u.ms = none)
      (fetches : fetch base u = some instruction) (exec : step instruction u = v)
      {trace : List Event} (remaining : Fetched base v trace t) :
      Fetched base u (observe instruction u :: trace) t :=
    Fetched.next live fetches (exec.symm ▸ remaining)
  by_cases localClient : role = 0#64
  · have blocked : ¬needsCredit s := fun h => h.1 localClient
    rw [if_neg blocked]
    let t : Cpu := {a with rip := base + 164}
    have toProbe : a.rip + 2#64 + 58#64 = base + 164 := by
      change base + 104#64 + 2#64 + 58#64 = _
      simp only [BitVec.add_assoc]
      rfl
    have endRun : step client a = t :=
      (jumpTaken a .e 58 live (by simpa [Cc.eval, z0] using localClient) (toProbe.symm ▸ target)).trans
        (by change {a with rip := a.rip + 2#64 + 58#64} = t; rw [toProbe])
    refine ⟨t, ?_, rfl, live, rfl, rfl, rfl⟩
    have same : s.mem.readSize .q (s.regs.rbx + 16#64) = 0#64 := localClient
    simpa [creditPrefixTrace, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get,
      Cpu.getReg, index, client, a, pc, same] using one s a t index live f0 h0
        (one a t t client live f1 endRun (.done t))
  · have h1 : step client a = b :=
      (jumpSkipped a .e 58 live (by simpa [Cc.eval, z0] using localClient)).trans (by
        change {a with rip := base + 104#64 + 2#64} = b
        rw [BitVec.add_assoc]
        rfl)
    have same : s.mem.readSize .q (s.regs.rbx + 16#64) ≠ 0#64 := localClient
    have first {t : Cpu} {trace : List Event} (run : Fetched base c trace t) :=
      one s a t index live f0 h0 (one a b t client live f1 h1 (one b c t tested live f2 h2 run))
    by_cases validated : flags &&& 32#64 = 0#64
    · have needed : needsCredit s := ⟨localClient, validated⟩
      rw [if_pos needed]
      let t : Cpu := {c with rip := base + 116}
      have finish : step allowed c = t :=
        (jumpSkipped c .ne 48 live (by simpa [Cc.eval, z2] using validated)).trans (by
          change {c with rip := base + 114#64 + 2#64} = t
          rw [BitVec.add_assoc]
          rfl)
      refine ⟨t, ?_, rfl, live, rfl, rfl, rfl⟩
      simpa [creditPrefixTrace, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get,
        Cpu.getReg, index, client, tested, allowed, a, b, c, pc, same] using
        first (one c t t allowed live f3 finish (.done t))
    · have notNeeded : ¬needsCredit s := fun h => validated h.2
      rw [if_neg notNeeded]
      let t : Cpu := {c with rip := base + 164}
      have toProbe : c.rip + 2#64 + 48#64 = base + 164 := by
        change base + 114#64 + 2#64 + 48#64 = _
        simp only [BitVec.add_assoc]
        rfl
      have finish : step allowed c = t :=
        (jumpTaken c .ne 48 live (by simpa [Cc.eval, z2] using validated) (toProbe.symm ▸ target)).trans
          (by change {c with rip := c.rip + 2#64 + 48#64} = t; rw [toProbe])
      refine ⟨t, ?_, rfl, live, rfl, rfl, rfl⟩
      simpa [creditPrefixTrace, observe, Quic.PTOPeriod.X86_64.observe, Ea.addr, Ea.offset, Regs.get,
        Cpu.getReg, index, client, tested, allowed, a, b, c, pc, same] using
        first (one c t t allowed live f3 finish (.done t))

end Quic.SetLossTimer.RFC9002.X86_64
