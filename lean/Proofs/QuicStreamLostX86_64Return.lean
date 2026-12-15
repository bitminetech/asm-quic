import Proofs.QuicCrxTouchesX86Blocks
import Proofs.QuicStreamLostX86_64Prologue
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

open Quic.Rd8.X86_64 (allOnes)
structure Popping (c : Call os) (data : Bytes) (j n : Nat) (s : Cpu) : Prop where
  view : View c data 6 s
  live : s.ms = none
  sp : s.regs.rsp = Offset (frame c.d.b).base j
  pc : s.rip = Offset c.d.b.entry n

def recover (c : Call os) (s : Cpu) (r : GPR) (j n : Nat) :=
  {s with regs := ({s.regs with rsp := Offset (frame c.d.b).base (120-8*j+8)}).set r (savedValue c.s j), rip := Offset c.d.b.entry n}

theorem popReg (s : Cpu) (g : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg g), n⟩ s =
      {s with regs := ({s.regs with rsp := s.regs.rsp + 8}).set g (s.mem.readSize .q s.regs.rsp), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.popValue,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,allOnes,Value.writeView,Regs.set,Regs.get]

theorem popAt {data : Bytes} {n : Nat} (j : Nat) (r : GPR) (w idx : Nat)
    (h : Popping c data (120-8*j) n s) (hj : j < 6)
    (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = n)
    (dec : inst ⟨idx,hi⟩ = ⟨.pop .q (.reg r),w⟩)
    (keep : (recover c s r j (n+w)).regs.rsp = Offset (frame c.d.b).base (120-8*j+8)) :
    Route c s [cpu c.d.key n w (some (Offset (frame c.d.b).base (120-8*j),8)) none] (recover c s r j (n+w)) ∧
    Popping c data (120-8*j+8) (n+w) (recover c s r j (n+w)) := by
  subst n
  refine ⟨tick hi h.pc h.live h.view.images.caller dec ?_ ?_ ?_,h.view,h.live,keep,rfl⟩
  · change (s.rip,w,some (s.regs.rsp,8),none) = (_ : Access)
    rw [h.pc,h.sp];rfl
  · exact ⟨fun _ z => by cases z;exact .inr (.inr (onStack c (by omega))),fun _ z => by cases z⟩
  · have e := h.view.saved hj
    rw [saveAddr] at e
    rw [popReg s r w h.live,h.pc,h.sp,e]
    unfold recover
    rw [show Offset (frame c.d.b).base (120-8*j) + 8 =
      Offset (frame c.d.b).base (120-8*j+8) from offPlus _ _ 8]
    simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem doReturn {data : Bytes} (h : Popping c data 128 126 s) :
    Route c s [cpu c.d.key 126 1 (some (Offset (frame c.d.b).base 128,8)) none]
      {s with regs := {s.regs with rsp := c.d.b.sp + 8}, rip := c.d.b.ret} := by
  have sp : s.regs.rsp = c.d.b.sp := by rw [h.sp];simp only [Offset,frame];bv_omega
  refine tick (i := 36) (op := ⟨.ret,1⟩) (by decide) h.pc h.live h.view.images.caller rfl ?_ ?_ ?_
  · change (s.rip,1,some (s.regs.rsp,8),none) = (_ : Access)
    rw [h.pc,h.sp];rfl
  · exact ⟨fun _ z => by cases z;exact .inr (.inr (onStack c (by decide))),fun _ z => by cases z⟩
  · rw [Quic.CrxTouches.X86_64.returnToCaller s h.live (by rw [sp,h.view.link];exact c.canonicalReturn),sp,h.view.link]

theorem popTail {data : Bytes} {status : Nat} (h0 : Popping c data 80 116 s)
    (frameOk : Frame c s) (ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s)
    (value : s.regs.rax = BitVec.ofNat 64 status) :
    ∃ t, (ABI c t ∧ Frame c t ∧ t.regs.rax = BitVec.ofNat 64 status ∧
      View c data 6 t) ∧ Route c s (exitEvents c.d.key).tail t := by
  obtain ⟨p1,h1⟩ := popAt 5 .r15 2 30 h0 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p2,h2⟩ := popAt 4 .r14 2 31 h1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p3,h3⟩ := popAt 3 .r13 2 32 h2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p4,h4⟩ := popAt 2 .r12 2 33 h3 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p5,h5⟩ := popAt 1 .rbp 1 34 h4 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p6,h6⟩ := popAt 0 .rbx 1 35 h5 (by decide) (by decide) rfl rfl rfl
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
  · exact h0.view

theorem exitBlock {data : Bytes} {status : Nat} (h : At c data 112 s)
    (value : s.regs.rax = BitVec.ofNat 64 status) :
    ∃ t, (ABI c t ∧ Frame c t ∧ t.regs.rax = BitVec.ofNat 64 status ∧
      View c data 6 t) ∧ Route c s (exitEvents c.d.key) t := by
  let b := {s with regs := {s.regs with rsp := s.regs.rsp+72}, flags := Flags.add .q s.regs.rsp 72 s.flags, rip := s.rip+4}
  have first : Route c s [cpu c.d.key 112 4 none none] b := by
    refine tick (i := 29) (op := ⟨.bin .add .q (.reg .rsp) (.imm 72),4⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (s.rip,4,none,none) = (_ : Access)
      rw [h.2];rfl
    · simp [Safe]
    · have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      simp [b,step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,Regs.get,
        Regs.set,Value.trunc,Size.mask,mask,Flags.addResult]
  have h0 : Popping c data 80 116 b := by
    refine ⟨h.1.view,h.1.live,?_,?_⟩
    · change s.regs.rsp+72 = _;rw [h.1.sp];simp only [fp,frame,Offset];bv_omega
    · change s.rip+4 = _;rw [h.2];exact offPlus _ 112 4
  obtain ⟨t,inv,tail⟩ := popTail h0 h.1.frame h.1.ambient value
  exact ⟨t,inv,first.cons tail⟩

end Quic.StreamLoss.X86_64
