import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Recover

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

def exitEvents (k : Public) :=
  [cpu k 453 4 none none,
       cpu k 457 2 (some ((Offset (frame k.b).base 80),8)) none,
       cpu k 459 2 (some ((Offset (frame k.b).base 88),8)) none,
       cpu k 461 2 (some ((Offset (frame k.b).base 96),8)) none,
       cpu k 463 2 (some ((Offset (frame k.b).base 104),8)) none,
       cpu k 465 1 (some ((Offset (frame k.b).base 112),8)) none,
       cpu k 466 1 (some ((Offset (frame k.b).base 120),8)) none,
       cpu k 467 1 (some ((Offset (frame k.b).base 128),8)) none]

theorem doReturn {data : Bytes} (h : Popping c data 128 467 s) :
    Route c s [cpu c.d.key 467 1 (some (Offset (frame c.d.b).base 128,8)) none]
      {s with regs := {s.regs with rsp := c.d.b.sp + 8}, rip := c.d.b.ret} := by
  have sp : s.regs.rsp = c.d.b.sp := by rw [h.sp];simp only [Offset,frame];bv_omega
  refine tick (i := 123) (op := ⟨.ret,1⟩) (by decide) h.pc h.live h.view.images.caller rfl ?_ ?_ ?_
  · change (s.rip,1,some (s.regs.rsp,8),none) = (_ : Access)
    rw [h.pc,h.sp];rfl
  · exact ⟨fun _ z => by cases z;exact .inr (.inr (onStack c (by decide))),fun _ z => by cases z⟩
  · rw [Quic.CrxTouches.X86_64.returnToCaller s h.live (by rw [sp,h.view.link];exact c.canonicalReturn),sp,h.view.link]

theorem popTail {data : Bytes} {status : Nat} (h0 : Popping c data 80 457 s)
    (frameOk : Frame c s) (ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s)
    (value : s.regs.rax = BitVec.ofNat 64 status) :
    ∃ t, Invariant c (.returned status) data t ∧ Route c s (exitEvents c.d.key).tail t := by
  obtain ⟨p1,h1⟩ := popAt 5 .r15 2 117 h0 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p2,h2⟩ := popAt 4 .r14 2 118 h1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p3,h3⟩ := popAt 3 .r13 2 119 h2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p4,h4⟩ := popAt 2 .r12 2 120 h3 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p5,h5⟩ := popAt 1 .rbp 1 121 h4 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p6,h6⟩ := popAt 0 .rbx 1 122 h5 (by decide) (by decide) rfl rfl rfl
  have tail := doReturn h6
  have route := p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (p6.cons tail)))))
  let t := {s with regs := {s.regs with rsp := c.d.b.sp+8,rbx := c.s.regs.rbx,rbp := c.s.regs.rbp,r12 := c.s.regs.r12,r13 := c.s.regs.r13,r14 := c.s.regs.r14,r15 := c.s.regs.r15}, rip := c.d.b.ret}
  have normalized : Route c s (exitEvents c.d.key).tail t := by
    simp only [recover,Regs.set,savedValue] at route
    exact route
  refine ⟨t,?_,normalized⟩
  refine ⟨⟨?_,rfl,?_,?_,?_⟩,?_,?_,?_⟩
  · exact h0.live
  · rw [c.sp] <;> rfl
  · exact ambient
  · intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · exact frameOk
  · exact value
  · exact h0.view.state

theorem exitBlock {data : Bytes} {status : Nat} (h : At c data 453 s)
    (value : s.regs.rax = BitVec.ofNat 64 status) :
    ∃ t, Invariant c (.returned status) data t ∧ Route c s (exitEvents c.d.key) t := by
  let b := {s with regs := {s.regs with rsp := s.regs.rsp+72}, flags := Flags.add .q s.regs.rsp 72 s.flags, rip := s.rip+4}
  have first : Route c s [cpu c.d.key 453 4 none none] b := by
    refine tick (i := 116) (op := ⟨.bin .add .q (.reg .rsp) (.imm 72),4⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (s.rip,4,none,none) = (_ : Access)
      rw [h.2];rfl
    · simp [Safe]
    · have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      simp [b,step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,Regs.get,
        Regs.set,Value.trunc,Size.mask,mask,Flags.addResult]
  have h0 : Popping c data 80 457 b := by
    refine ⟨h.1.view,h.1.live,?_,?_⟩
    · change s.regs.rsp+72 = _;rw [h.1.sp];simp only [fp,frame,Offset];bv_omega
    · change s.rip+4 = _;rw [h.2];exact offPlus _ 453 4
  obtain ⟨t,inv,tail⟩ := popTail h0 h.1.frame h.1.ambient value
  exact ⟨t,inv,first.cons tail⟩

end Quic.HistoryReserve.X86_64
