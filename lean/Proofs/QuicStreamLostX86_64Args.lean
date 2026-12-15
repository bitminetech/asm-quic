import Proofs.QuicStreamLostX86_64Stores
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

theorem listAt (h : At c c.d.marked 76 s) (base : s.regs.rbp = c.d.b.state) :
    let t := {s with regs := {s.regs with rdi := c.d.b.state+128}, rip := Offset c.d.b.entry 83}
    Route c s [cpu c.d.key 76 7 none none] t ∧ At c c.d.marked 83 t := by
  have inc : s.rip + 7#64 = Offset c.d.b.entry 83 := by rw [h.2];exact offPlus _ 76 7
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  refine ⟨tick (i := 23) (op := ⟨.lea .q .rdi {base := some .rbp,disp := 128},7⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,7,none,none) = (_ : Access);rw [h.2];rfl
  · simp [Safe]
  · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Value.trunc,Size.mask,
      Ea.addr,Ea.offset,Regs.get,Regs.set,mask,inc]
    rw [base]
    try rfl

end Quic.StreamLoss.X86_64
