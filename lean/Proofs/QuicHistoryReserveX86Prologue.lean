import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Push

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


theorem prologue (c : Call os) :
    ∃ s, At c c.d.a.readByte 14 s ∧ s.regs.rdi = c.d.b.state ∧ s.regs.rsi = c.d.b.request ∧
      Route c c.s (pushedEvents c.d.key ++ [cpu c.d.key 10 4 none none]) s := by
  obtain ⟨s,h,ambient,state,input,path⟩ := pushes c
  let t := {s with regs := {s.regs with rsp := s.regs.rsp-72}, flags := Flags.sub .q s.regs.rsp 72 s.flags, rip := s.rip+4}
  have last : Route c s [cpu c.d.key 10 4 none none] t := by
    refine tick (i := 6) (op := ⟨.bin .sub .q (.reg .rsp) (.imm 72),4⟩)
      (by decide) h.pcAt h.live h.view.images.caller rfl ?_ ?_ ?_
    · change (s.rip,4,none,none) = (_ : Access)
      rw [h.pcAt];rfl
    · simp [Safe]
    · have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      simp [t,step,Cpu.stopped,h.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,Regs.get,
        Regs.set,Value.trunc,Size.mask,mask,Flags.subResult]
  refine ⟨t,⟨⟨h.view,h.view.images,?_,h.live,?_,ambient⟩,?_⟩,state,input,.append path last⟩
  · exact fun x a b => h.view.outside x a b
  · change s.regs.rsp-72 = _;rw [h.sp];simp only [fp,frame,Offset];bv_omega
  · change s.rip+4 = _;rw [h.pcAt];exact offPlus _ 10 4

end Quic.HistoryReserve.X86_64
