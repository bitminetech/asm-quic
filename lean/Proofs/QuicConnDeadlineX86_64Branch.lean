import Proofs.QuicActionX86_64Loop
import Proofs.QuicConnDeadlineX86_64Setup
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false

theorem stateCheck {prior : Address} (k : Flow c s (c.d.entry+17) prior) :
    ∃ t, Route c s ((block c.d.toArgs 8).drop 7) t ∧
      Flow c t (if c.d.t.state = 5 then c.d.entry+24 else c.d.entry+44) prior := by
  let a : Cpu := {s with flags := Flags.sub .q c.d.t.state 5 s.flags,rip := c.d.entry+22}
  let next := if c.d.t.state = 5 then c.d.entry+24 else c.d.entry+44
  let b : Cpu := {a with rip := next}
  have read : s.mem.readSize .q (c.d.conn+8#64) = c.d.t.state := congrArg Timers.state (timers k).symm
  have fit : inside c.d.connection (c.d.conn+8) 8 :=
    (portion c.loans.conn (i := 8) (n := 8) (by change 8+8 ≤ 2520;decide)).2
  have x : Route c s [(c.d.entry+17,some (c.d.conn+8,8),none)] a := by
    refine tick (i := 7) (op := ⟨.bin .cmp .q (.mem {base := some .rbx,disp := 8}) (.imm 5),5⟩)
      (by decide) k.pc k.live k.mem rfl ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,k.pc,Ea.addr,Ea.offset,Regs.get,k.conn]
    · simp [a,step,Cpu.stopped,k.live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,
        Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,k.pc,k.conn,Cpu.undefBit] <;> rw [read]
    · intro a n eq;cases eq;exact .inl fit
  have y : Route c a [(c.d.entry+22,none,none)] b := by
    refine quiet (i := 8) (op := ⟨.jcc .ne 20,2⟩) (by decide) rfl k.live k.mem rfl rfl ?_
    have canon : canonical (c.d.entry+44#64) = true := c.canon c.d.code (by simp [Data.texts]) _
      (member c.loans.codeValid (i := 44) (by rw [width];decide))
    have flag : Cc.eval .ne a.flags = !decide (c.d.t.state = 5) := by
      simp [a,Cc.eval,Action.X86_64.zeroFlag]
      exact Bool.eq_iff_iff.mpr (by simp)
    have live : a.ms = none := k.live
    have pc : a.rip = c.d.entry+22 := rfl
    by_cases h : c.d.t.state = 5#64 <;> simp [step,Cpu.stopped,live,Op.lockIllegal,flag,h,Cpu.setRipChecked,
      Cpu.setRip,pc,BitVec.add_assoc,canon,b,next] <;> rfl
  exact ⟨b,.cons x y,⟨⟨k.mem,k.live,k.conn,k.node,k.wake,k.ambient,k.r13,k.r14,k.r15,k.savedr12,
    k.savedrbp,k.savedrbx,k.savedret⟩,rfl,k.sp,k.current⟩⟩

theorem handshakeCheck {prior : Address} (k : Back c s (c.d.entry+134) prior) :
    ∃ t, Route c s (block c.d.toArgs 10) t ∧
      Back c t (if c.d.t.flags &&& 16 = 0 then c.d.entry+144 else c.d.entry+178) prior := by
  let a : Cpu :=
    let (af,q) := s.undefBit
    {q with flags := Flags.logic .q (c.d.t.flags &&& 16) af q.flags,rip := c.d.entry+142}
  let next := if c.d.t.flags &&& 16 = 0 then c.d.entry+144 else c.d.entry+178
  let b : Cpu := {a with rip := next}
  have read : s.mem.readSize .q (c.d.conn+72#64) = c.d.t.flags := congrArg Timers.flags (timers k.toFlow).symm
  have fit : inside c.d.connection (c.d.conn+72) 8 :=
    (portion c.loans.conn (i := 72) (n := 8) (by change 72+8 ≤ 2520;decide)).2
  have x : Route c s [(c.d.entry+134,some (c.d.conn+72,8),none)] a := by
    refine tick (i := 31) (op := ⟨.bin .test .q (.mem {base := some .rbx,disp := 72}) (.imm 16),8⟩)
      (by decide) k.pc k.live k.mem rfl ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,k.pc,Ea.addr,Ea.offset,Regs.get,k.conn]
    · simp [a,step,Cpu.stopped,k.live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,
        Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,k.pc,k.conn,Cpu.undefBit] <;> rw [read]
    · intro a n eq;cases eq;exact .inl fit
  have y : Route c a [(c.d.entry+142,none,none)] b := by
    refine quiet (i := 32) (op := ⟨.jcc .ne 34,2⟩) (by decide) rfl k.live k.mem rfl rfl ?_
    have canon : canonical (c.d.entry+178#64) = true := c.canon c.d.code (by simp [Data.texts]) _
      (member c.loans.codeValid (i := 178) (by rw [width];decide))
    have flag : Cc.eval .ne a.flags = !decide (c.d.t.flags &&& 16 = 0) := by
      simp [a,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask,Cpu.undefBit]
      exact Bool.eq_iff_iff.mpr (by simp)
    have live : a.ms = none := k.live
    have pc : a.rip = c.d.entry+142 := rfl
    by_cases h : c.d.t.flags &&& 16#64 = 0#64 <;> simp [step,Cpu.stopped,live,Op.lockIllegal,flag,h,Cpu.setRipChecked,
      Cpu.setRip,pc,BitVec.add_assoc,canon,b,next] <;> rfl
  exact ⟨b,.cons x y,⟨⟨⟨k.mem,k.live,k.conn,k.node,k.wake,k.ambient,k.r13,k.r14,k.r15,k.savedr12,
    k.savedrbp,k.savedrbx,k.savedret⟩,rfl,k.sp,k.current⟩,k.zero⟩⟩

end Quic.ConnDeadline.X86_64
