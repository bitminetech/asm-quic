import Proofs.QuicStreamLostX86_64Ready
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

theorem offPlus (x : Address) (i j : Nat) : Offset (Offset x i) j = Offset x (i+j) := by
  simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]

open Quic.Rd8.X86_64 (allOnes)

structure Saving (c : Call os) (j pc : Nat) (s : Cpu) : Prop where
  view : View c c.d.m j s
  live : s.ms = none
  sp : s.regs.rsp = Offset (frame c.d.b).base (128-8*j)
  pcAt : s.rip = Offset c.d.b.entry pc

def save (c : Call os) (s : Cpu) (j pc : Nat) :=
  {s with regs := {s.regs with rsp := Offset (frame c.d.b).base (120-8*j)},mem := s.mem.writeSize .q (savedAt c.d j) (savedValue c.s j),rip := Offset c.d.b.entry pc}

theorem pushReg (s : Cpu) (g : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg g),n⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp-8},mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.get g),rip := s.rip+BitVec.ofNat 64 n} := by
  simp [step,Cpu.stopped,live,Op.lockIllegal,Cpu.push,Cpu.readOperand,Cpu.writeMem,Cpu.getReg,
    Cpu.setReg,Cpu.setRip,Value.trunc,Size.bytes,Size.mask,allOnes,Value.writeView,Regs.set,Regs.get]

theorem saveOne (j pc w : Nat) (r : GPR) (h : Saving c j pc s) (hj : j < 6)
    (hi : j < encodings.length) (pos : off ⟨j,hi⟩ = pc)
    (dec : inst ⟨j,hi⟩ = ⟨.push .q (.reg r),w⟩) (v : s.regs.get r = savedValue c.s j) :
    Route c s [cpu c.d.key pc w none (some (Offset (frame c.d.b).base (120-8*j),8))] (save c s j (pc+w)) ∧
    Saving c (j+1) (pc+w) (save c s j (pc+w)) := by
  subst pc
  have lt : j < saveCount os.profile := by cases os <;> exact hj
  have eq : s.regs.rsp - 8 = Offset (frame c.d.b).base (120-8*j) := by
    rw [h.sp,show 128-8*j = 120-8*j+8 by omega];unfold Offset
    rw [BitVec.ofNat_add];bv_omega
  refine ⟨tick hi h.pcAt h.live h.view.images.caller dec ?_ ?_ ?_,?_,h.live,?_,rfl⟩
  · change (s.rip,w,none,some (s.regs.rsp-8,8)) = (_ : Access)
    rw [h.pcAt,eq];rfl
  · refine ⟨(fun _ z => by cases z),fun _ z => ?_⟩
    cases z
    exact .inr (HeapAlloc.Registered.inside_offset (r := frame c.d.b)
      (by rw [← frameIs os];exact frameValid c.d) (by change 120-8*j+8 ≤ 128;omega) (by change 0 < 8;decide))
  · rw [pushReg s _ _ h.live,v,eq,h.pcAt]
    unfold save
    rw [saveAddr];simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]
  · unfold View
    change MemoryView _ _ _ _ (bytes (s.mem.writeSize .q _ _))
    rw [putView _ _ _ (savedFits c.d lt)]
    exact h.view.save lt
  · rw [show 128-8*(j+1) = 120-8*j by omega];rfl

theorem savedAmbient (c : Call os) (s : Cpu) (j n : Nat) :
    HeapFree.X86_64.ambient (save c s j n) = HeapFree.X86_64.ambient s := rfl

theorem pushes (c : Call os) :
    ∃ s, Saving c 6 10 s ∧ HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s ∧
      s.regs.rdi = c.d.b.state ∧ s.regs.rsi = c.d.b.request ∧ Route c c.s ((pushedEvents c.d.key).take 6) s := by
  have h0 : Saving c 0 0 c.s := by
    refine ⟨MemoryView.init c.data,c.live,?_,?_⟩
    · rw [c.sp];simp only [Offset,frame];bv_omega
    · rw [c.pc];simp [Offset]
  obtain ⟨p1,h1⟩ := saveOne 0 0 1 .rbx h0 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p2,h2⟩ := saveOne 1 1 1 .rbp h1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p3,h3⟩ := saveOne 2 2 2 .r12 h2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p4,h4⟩ := saveOne 3 4 2 .r13 h3 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p5,h5⟩ := saveOne 4 6 2 .r14 h4 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p6,h6⟩ := saveOne 5 8 2 .r15 h5 (by decide) (by decide) rfl rfl rfl
  refine ⟨_,h6,?_,?_,?_,p1.cons (p2.cons (p3.cons (p4.cons (p5.cons p6))))⟩
  · simp only [savedAmbient]
  · simp only [save,c.state]
  · simp only [save,c.input]

theorem prologue (c : Call os) :
    ∃ s, At c c.d.m 14 s ∧ s.regs.rdi = c.d.b.state ∧ s.regs.rsi = c.d.b.request ∧
      Route c c.s (pushedEvents c.d.key) s := by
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

end Quic.StreamLoss.X86_64
