import Proofs.QuicAssignIDsX86Scan
import Proofs.QuicConnDeadlineX86_64Branch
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

private def scaled (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.rdi 1000
  {s₄ with
    regs := {s.regs with rdi := s.regs.rdi * 1000}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem scale_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.imulr .q .rdi (.reg .rdi) (some 1000),7⟩ s = scaled s := by
  simp [scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      show (Size.q != Size.b) = true by decide, mask, AssignIDs.X86_64.strideLow] <;> rfl

theorem compute {prior : Address} (k : Flow c s (c.d.entry+144) prior) :
    ∃ t, Route c s ((block c.d.toArgs 7).take 4) t ∧ Flow c t (c.d.entry+166) prior ∧
      t.mem.readSize .q (c.d.base+8) = c.d.t.handshake := by
  let a : Cpu := {s with regs := {s.regs with rdi := c.d.t.handshakeMs}, rip := c.d.entry+148}
  let b := scaled a
  let d : Cpu := {b with regs := {b.regs with rdi := c.d.t.handshake}, flags := Flags.add .q b.regs.rdi c.d.t.start b.flags, rip := c.d.entry+162}
  let t : Cpu := {d with mem := spill c s.mem 8 c.d.t.handshake,rip := c.d.entry+166}
  have ms : s.mem.readSize .q (c.d.node+104#64) = c.d.t.handshakeMs :=
    congrArg Timers.handshakeMs (timers k).symm
  have load : Route c s [(c.d.entry+144,some (c.d.node+104,8),none)] a := by
    refine tick (i := 33) (op := ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp,disp := 104}),4⟩)
      (by decide) k.pc k.live k.mem rfl ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,k.pc,Ea.addr,Ea.offset,Regs.get,k.node]
    · simp [a,step,Cpu.stopped,k.live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
        Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,k.pc,k.node,ms] <;> rfl
    · intro a n eq;cases eq
      exact .inr (.inl (portion c.loans.node (i := 104) (n := 8) (by change 104+8 ≤ 216;decide)).2)
  have scale : Route c a [(c.d.entry+148,none,none)] b := by
    exact quiet (i := 34) (op := ⟨.imulr .q .rdi (.reg .rdi) (some 1000),7⟩)
      (by decide) rfl k.live k.mem rfl rfl (scale_effect a k.live)
  have pc : b.rip = c.d.entry+155 := by change c.d.entry+148+7 = _;rw [BitVec.add_assoc];rfl
  have start : b.mem.readSize .q (c.d.conn+2328#64) = c.d.t.start :=
    congrArg Timers.start (timers k).symm
  have sum : Route c b [(c.d.entry+155,some (c.d.conn+2328,8),none)] d := by
    have conn : b.regs.rbx = c.d.conn := k.conn
    have live : b.ms = none := k.live
    have product : b.regs.rdi = c.d.t.handshakeMs * 1000#64 := rfl
    refine tick (i := 35) (op := ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rbx,disp := 2328}),7⟩)
      (by decide) pc live k.mem rfl ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,pc,Ea.addr,Ea.offset,Regs.get,conn]
    · simp [d,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,
        Value.writeView,Regs.get,Regs.set,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,
        BitVec.add_assoc,pc,conn,start,Flags.addResult,product,Timers.handshake,BitVec.add_comm]
      rw [BitVec.add_comm,BitVec.add_assoc];rfl
    · intro a n eq;cases eq
      exact .inl (portion c.loans.conn (i := 2328) (n := 8) (by change 2328+8 ≤ 2520;decide)).2
  have save : Route c d [(c.d.entry+162,none,some (c.d.base+8,8))] t := by
    have sp : d.regs.rsp = c.d.base+8 := k.sp
    have live : d.ms = none := k.live
    have pd : d.rip = c.d.entry+162 := rfl
    have word : d.regs.rdi = c.d.t.handshake := rfl
    refine tick (i := 36) (op := ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩)
      (by decide) pd live k.mem rfl ?_ ?_ (fun _ _ h => by cases h) ?_
    · simp [observe,pd,Ea.addr,Ea.offset,Regs.get,sp]
    · change step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi),4⟩ d = {d with mem := d.mem.writeSize .q (c.d.base+8) c.d.t.handshake,rip := c.d.entry+166}
      simp [step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.writeMem,Cpu.writeOperand,Cpu.getReg,Cpu.setRip,
        Regs.get,Value.trunc,Size.mask,mask,Ea.addr,Ea.offset,BitVec.add_assoc,pd,sp,word] <;> rfl
    · intro a n eq;cases eq;exact localFit c (i := 8) (by decide)
  have same (j) (hj : j+8 ≤ 56) (sep : 16 ≤ j) :=
    peekOther c s.mem c.d.t.handshake 8 j (by decide) hj (.inl sep)
  exact ⟨t,.cons load (.cons scale (.cons sum save)),
    ⟨⟨k.mem.trans (spillFrame c _ _ 8 (by decide)),k.live,k.conn,k.node,k.wake,k.ambient,
      k.r13,k.r14,k.r15,(same 24 (by decide) (by decide)).trans k.savedr12,
      (same 32 (by decide) (by decide)).trans k.savedrbp,
      (same 40 (by decide) (by decide)).trans k.savedrbx,
      (same 48 (by decide) (by decide)).trans k.savedret⟩,rfl,k.sp,
      (wakeOther c s.mem _ 8 (by decide)).trans k.current⟩,peekSelf c _ _ 8⟩

end Quic.ConnDeadline.X86_64
