import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Prologue

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}


theorem readCount (h : At c c.d.a.readByte 17 s) (req : s.regs.rsi = c.d.b.request) :
    let t := {s with regs := s.regs.set .rbx (BitVec.ofNat 64 c.d.key.g.slots), rip := s.rip+4}
    Route c s [cpu c.d.key 17 4 (some (Offset c.d.b.request 8,8)) none] t ∧
    At c c.d.a.readByte 21 t := by
  have eq : s.regs.get .rsi + 8 = Offset c.d.b.request 8 := by rw [show s.regs.get .rsi = _ from req];rfl
  have effect := loadWord s .rbx .rsi 8 4 h.1.live
  rw [eq,h.1.view.loadSlots] at effect
  refine ⟨tick (i := 8) (op := loadOp .rbx .rsi 8 4)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ effect,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,?_⟩
  · simp [observe,loadOp,Ea.addr,Ea.offset,Regs.get,h.2,req];exact ⟨rfl,rfl⟩
  · exact ⟨fun _ z => by cases z;exact .inr (.inl (inputCount c.d)),fun _ z => by cases z⟩
  · change s.rip+4 = _;rw [h.2];exact offPlus _ 17 4

theorem testCount (h : At c c.d.a.readByte 21 s) (regs : Registers c s .nonzero) :
    ∃ t, At c c.d.a.readByte (if c.d.a.requestSlots = 0 then 444 else 30) t ∧
      Registers c t .nonzero ∧ Route c s [cpu c.d.key 21 3 none none,cpu c.d.key 24 6 none none] t := by
  obtain ⟨state,count,req⟩ := regs
  let b := {s.undefBit.2 with flags := Flags.logic .q s.regs.rbx s.undefBit.1 s.undefBit.2.flags, rip := s.rip+3}
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have mid : Route c s [cpu c.d.key 21 3 none none] b := by
    refine tick (i := 9) (op := ⟨.bin .test .q (.reg .rbx) (.reg .rbx),3⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (s.rip,3,none,none) = (_ : Access)
      rw [h.2];rfl
    · simp [Safe]
    · have live : s.ms = none := h.1.live
      simp [b,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Regs.get,Value.trunc,Size.mask,mask,Cpu.undefBit]
  have flag : Cc.eval .e b.flags = true ↔ c.d.a.requestSlots = 0 := by
    have z : Cc.eval .e b.flags = (s.regs.rbx == 0) := by
      simp [b,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
    rw [z,beq_iff_eq,count];exact slotsEmpty c.d (slotLimit c.data)
  have hb : At c c.d.a.readByte 24 b := by
    refine ⟨⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,?_⟩
    change s.rip+3 = _;rw [h.2];exact offPlus _ 21 3
  obtain ⟨last,ht⟩ := longJump (yes := 444) .e 414 (c.d.a.requestSlots = 0) hb 10
    (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide) flag
  exact ⟨_,ht,⟨state,count,req⟩,mid.cons last⟩

theorem startBlock (c : Call os) :
    ∃ t, At c c.d.a.readByte (if c.d.a.requestSlots = 0 then 444 else 30) t ∧
      Registers c t .nonzero ∧ Route c c.s (events os c.d.key .start) t := by
  obtain ⟨s,h,state,req,p⟩ := prologue c
  obtain ⟨p1,h1⟩ := moveAt .r15 .rdi h 7 (by decide) rfl rfl (x := c.d.b.state) state rfl
  obtain ⟨p2,h2⟩ := readCount h1 req
  obtain ⟨t,ht,regs,last⟩ := testCount h2 ⟨rfl,rfl,req⟩
  exact ⟨t,ht,regs,.append p (p1.cons (p2.cons last))⟩

end Quic.HistoryReserve.X86_64
