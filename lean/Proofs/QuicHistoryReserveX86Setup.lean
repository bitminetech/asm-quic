import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Step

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

variable {data : Bytes} {dest cap : Nat}

theorem localSafe (c : Call os) {i : Nat} (hi : i+8 ≤ 120) :
    inside (stack c.d.b) (Offset (fp c.d.b) i) 8 := by
  have h := c.d.valid.frame
  rw [stackFrame] at h
  have eq : Offset (fp c.d.b) i = Offset (stack c.d.b).base (8+i) := by
    simp only [Offset,fp,stack,BitVec.ofNat_add];bv_omega
  rw [eq]
  exact HeapAlloc.Registered.inside_offset h (by change 8+i+8 ≤ 136;omega) (by decide)

theorem setupCopy (h : Invariant c (.setup dest cap) data s) :
    Reaches c s .setup (.copying dest cap 0) data := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r15,r12,r13,n,ptr,sz,src,dst⟩ := regs
  let t := { s with regs := { s.regs with rcx := localWord c s 8 },rip := s.rip+5 }
  have route : Route c s (events os c.d.key .setup) t := by
    let op : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 8 }), 5⟩
    let e : Access := (Offset c.d.b.entry 345,5,some (Offset (fp c.d.b) 8,8),none)
    have adj : Offset (fp c.d.b) 8 = Offset (frame c.d.b).base 16 := by
      unfold Offset fp frame;dsimp;bv_omega
    have matchEvent : events os c.d.key .setup = [.caller e] := by unfold e;rw [adj];rfl
    rw [matchEvent]
    refine tick (i := 87) (op := op) (by decide) pc ready.live ready.code.caller rfl ?_ ?_ ?_
    · simp [observe,op,e,Ea.addr,Ea.offset,Regs.get,pc,ready.sp,Offset,location]
    · exact ⟨fun _ h => by cases h; exact Or.inr (Or.inr (localSafe c (by decide))),fun _ h => by cases h⟩
    · simp (config := {decide := true}) [op,step,Cpu.stopped,ready.live,wellFormed2,
        Op.lockIllegal,Operand.isMem,Operand.locked,Cpu.writeOperand,Cpu.readOperand,Cpu.setReg,
        Cpu.setRip,Regs.set,Regs.get,Ea.addr,Ea.offset,ready.sp,Value.trunc,Value.writeView,Value.zext,
        t,localWord,Offset]
      try rfl
  refine finishBlock ?_ route trivial
  refine ⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,?_,?_⟩
  · change s.rip+5 = Offset c.d.b.entry 350
    rw [pc];change Offset c.d.b.entry 345 + 5 = _
    unfold Offset;bv_omega
  · simp only [Registers,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    exact ⟨r15,r12,r13,n,ptr,sz,src,dst,n⟩


end Quic.HistoryReserve.X86_64
