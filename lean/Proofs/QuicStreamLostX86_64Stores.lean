import Proofs.QuicStreamLostX86_64Stack
namespace Quic.StreamLoss.X86_64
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

theorem capAt (h : At c c.d.marked 93 s) :
    let t := {spill c s 56 4 with rip := Offset c.d.b.entry 102}
    Route c s [cpu c.d.key 93 9 none (some (Offset (frame c.d.b).base 56,8))] t ∧
      At c c.d.marked 102 t := by
  have inc : s.rip + 9#64 = Offset c.d.b.entry 102 := by rw [h.2];exact offPlus _ 93 9
  have eq : slot c.d.b os.profile 56 = Offset (frame c.d.b).base 56 := by
    unfold slot;rw [stackFrame];rfl
  have adj : Offset (frame c.d.b).base 56 = Offset (fp c.d.b) 48 := by
    simp only [Offset,frame,fp];bv_omega
  have safe := spillSafe c (packet16 os)
  rw [eq] at safe
  have ready := h.1.spilled (packet16 os) 4
  refine ⟨tick (i := 26) (op := ⟨.mov .q (.mem {base := some .rsp,disp := 48}) (.imm 4),9⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_,
    ⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  · rw [adj]
    simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨(fun _ z => by cases z),(fun _ z => by cases z;exact Or.inr safe)⟩
  · unfold spill
    rw [eq,adj]
    simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setRip,Regs.get,
      Ea.addr,Ea.offset,Value.trunc,Size.mask,h.1.sp,inc]
    try rfl

end Quic.StreamLoss.X86_64
