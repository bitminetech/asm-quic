import Proofs.QuicStreamFrameX86Init
import Proofs.QuicStreamFrameInstalled

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 11000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def saved (s : Cpu) : List (Nat × Address) :=
  [(136,s.regs.r15),(144,s.regs.r14),(152,s.regs.r13),(160,s.regs.r12),(168,s.regs.rbp),(176,s.regs.rbx)]

def initialSlots (s : Cpu) : List (Nat × Address) :=
  saved s

def initLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 1,1,[(.write,cell p b 168,8)]⟩,
   ⟨b.entry + 2,2,[(.write,cell p b 160,8)]⟩,
   ⟨b.entry + 4,2,[(.write,cell p b 152,8)]⟩,
   ⟨b.entry + 6,2,[(.write,cell p b 144,8)]⟩,
   ⟨b.entry + 8,2,[(.write,cell p b 136,8)]⟩,
   ⟨b.entry + 10,7,[]⟩]

theorem initScope (e : Loaded l a) : Scoped os.profile a.b (initLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 184 := by cases os <;> rfl
  unfold initLog
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 168,8))
    (show writes os.profile a.b (cell os.profile a.b 168) 8 from
      .inr (.inr (.inr (g.frameWord (off := 168) (by rw [fs];decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 160,8))
    (show writes os.profile a.b (cell os.profile a.b 160) 8 from
      .inr (.inr (.inr (g.frameWord (off := 160) (by rw [fs];decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 152,8))
    (show writes os.profile a.b (cell os.profile a.b 152) 8 from
      .inr (.inr (.inr (g.frameWord (off := 152) (by rw [fs];decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 144,8))
    (show writes os.profile a.b (cell os.profile a.b 144) 8 from
      .inr (.inr (.inr (g.frameWord (off := 144) (by rw [fs];decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 136,8))
    (show writes os.profile a.b (cell os.profile a.b 136) 8 from
      .inr (.inr (.inr (g.frameWord (off := 136) (by rw [fs];decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 7) (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem Framed.sameMem {s t : Cpu} (f : Framed a s) (same : t.mem = s.mem) :
    Framed a t := by
  unfold Framed
  rw [same]
  exact f

private theorem ambient1 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (Quic.TPWrite.X86_64.op53 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient2 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init1 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient3 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init2 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient4 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init3 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient5 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init4 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient6 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init5 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient7 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init6 s) = Quic.HeapFree.X86_64.ambient s := rfl

theorem prologue (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.regs.rsp = a.b.fp os.profile ∧ t.rip = a.b.entry + 17 ∧
    t.regs.rdi = a.b.arena ∧ t.regs.rsi = a.b.stream ∧ t.regs.rdx = a.b.request ∧
    t.regs.rcx = a.b.packet ∧ t.regs.r8 = a.b.output ∧ t.regs.r9 = a.b.report ∧
    t.ms = none ∧ t.flags.df = false ∧
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial := by
  let u1 := Quic.TPWrite.X86_64.op53 a.initial
  have g := e.geometry
  have fs : frame os.profile = 184 := by cases os <;> rfl
  have b0 := Installed.start os.profile a.b (bytes a.initial.mem)
  obtain ⟨r0,f1,sp1,p1,m0⟩ := beginFrame e c
  change Framed a u1 at f1
  change u1.rip = a.b.entry + 1 at p1
  have z0 : a.b.sp - 8 = cell os.profile a.b 176 := by
    rw [cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  rw [z0] at m0
  have b1 := b0.push g (i := 176) (u := bytes u1.mem)
    (by rw [fs];decide) (by decide) (by simp) m0
  let u2 := init1 u1
  have a1 : u1.regs.rsp-8 = cell os.profile a.b 168 := by
    change a.initial.regs.rsp-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok1_0 : writes os.profile a.b (cell os.profile a.b 168) 8 :=
    .inr (.inr (.inr (g.frameWord (off := 168) (by rw [fs];decide) (by decide))))
  have live1 : u1.ms = none := e.live
  have r1 := atInit1 e f1 live1 p1
  change Path engine os.profile a.b [⟨u1.rip,1,[(.write,u1.regs.rsp-8,8)]⟩] u1 u2 at r1
  rw [p1,a1] at r1
  obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := a.initial.regs.rbp) ok1_0 (by rw [← a1];rfl)
  have b2 := b1.push g (i := 168) (by rw [fs];decide) (by decide) (by simp) m1
  have p2 : u2.rip = a.b.entry + 2 := by
    change u1.rip + 1 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := init2 u2
  have a2 : u2.regs.rsp-8 = cell os.profile a.b 160 := by
    change a.initial.regs.rsp-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok2_0 : writes os.profile a.b (cell os.profile a.b 160) 8 :=
    .inr (.inr (.inr (g.frameWord (off := 160) (by rw [fs];decide) (by decide))))
  have live2 : u2.ms = none := live1
  have r2 := atInit2 e f2 live2 p2
  change Path engine os.profile a.b [⟨u2.rip,2,[(.write,u2.regs.rsp-8,8)]⟩] u2 u3 at r2
  rw [p2,a2] at r2
  obtain ⟨f3,m2⟩ := store_at e f2 (t := u3) (w := a.initial.regs.r12) ok2_0 (by rw [← a2];rfl)
  have b3 := b2.push g (i := 160) (by rw [fs];decide) (by decide) (by simp) m2
  have p3 : u3.rip = a.b.entry + 4 := by
    change u2.rip + 2 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := init3 u3
  have a3 : u3.regs.rsp-8 = cell os.profile a.b 152 := by
    change a.initial.regs.rsp-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok3_0 : writes os.profile a.b (cell os.profile a.b 152) 8 :=
    .inr (.inr (.inr (g.frameWord (off := 152) (by rw [fs];decide) (by decide))))
  have live3 : u3.ms = none := live2
  have r3 := atInit3 e f3 live3 p3
  change Path engine os.profile a.b [⟨u3.rip,2,[(.write,u3.regs.rsp-8,8)]⟩] u3 u4 at r3
  rw [p3,a3] at r3
  obtain ⟨f4,m3⟩ := store_at e f3 (t := u4) (w := a.initial.regs.r13) ok3_0 (by rw [← a3];rfl)
  have b4 := b3.push g (i := 152) (by rw [fs];decide) (by decide) (by simp) m3
  have p4 : u4.rip = a.b.entry + 6 := by
    change u3.rip + 2 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := init4 u4
  have a4 : u4.regs.rsp-8 = cell os.profile a.b 144 := by
    change a.initial.regs.rsp-8-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok4_0 : writes os.profile a.b (cell os.profile a.b 144) 8 :=
    .inr (.inr (.inr (g.frameWord (off := 144) (by rw [fs];decide) (by decide))))
  have live4 : u4.ms = none := live3
  have r4 := atInit4 e f4 live4 p4
  change Path engine os.profile a.b [⟨u4.rip,2,[(.write,u4.regs.rsp-8,8)]⟩] u4 u5 at r4
  rw [p4,a4] at r4
  obtain ⟨f5,m4⟩ := store_at e f4 (t := u5) (w := a.initial.regs.r14) ok4_0 (by rw [← a4];rfl)
  have b5 := b4.push g (i := 144) (by rw [fs];decide) (by decide) (by simp) m4
  have p5 : u5.rip = a.b.entry + 8 := by
    change u4.rip + 2 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := init5 u5
  have a5 : u5.regs.rsp-8 = cell os.profile a.b 136 := by
    change a.initial.regs.rsp-8-8-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok5_0 : writes os.profile a.b (cell os.profile a.b 136) 8 :=
    .inr (.inr (.inr (g.frameWord (off := 136) (by rw [fs];decide) (by decide))))
  have live5 : u5.ms = none := live4
  have r5 := atInit5 e f5 live5 p5
  change Path engine os.profile a.b [⟨u5.rip,2,[(.write,u5.regs.rsp-8,8)]⟩] u5 u6 at r5
  rw [p5,a5] at r5
  obtain ⟨f6,m5⟩ := store_at e f5 (t := u6) (w := a.initial.regs.r15) ok5_0 (by rw [← a5];rfl)
  have b6 := b5.push g (i := 136) (by rw [fs];decide) (by decide) (by simp) m5
  have p6 : u6.rip = a.b.entry + 10 := by
    change u5.rip + 2 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := init6 u6
  have live6 : u6.ms = none := live5
  have r6 := atInit6 e f6 live6 p6
  change Path engine os.profile a.b [⟨u6.rip,7,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have f7 : Framed a u7 := f6.sameMem rfl
  have p7 : u7.rip = a.b.entry + 17 := by
    change u6.rip + 7 = _
    rw [p6,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (initLog os.profile a.b) u1 u7 :=
    r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))
  have rdi_1 : u1.regs.rdi = a.b.arena := e.arenaArg
  have rdi_2 : u2.regs.rdi = a.b.arena := rdi_1
  have rdi_3 : u3.regs.rdi = a.b.arena := rdi_2
  have rdi_4 : u4.regs.rdi = a.b.arena := rdi_3
  have rdi_5 : u5.regs.rdi = a.b.arena := rdi_4
  have rdi_6 : u6.regs.rdi = a.b.arena := rdi_5
  have rdi_7 : u7.regs.rdi = a.b.arena := rdi_6
  have rsi_1 : u1.regs.rsi = a.b.stream := e.streamArg
  have rsi_2 : u2.regs.rsi = a.b.stream := rsi_1
  have rsi_3 : u3.regs.rsi = a.b.stream := rsi_2
  have rsi_4 : u4.regs.rsi = a.b.stream := rsi_3
  have rsi_5 : u5.regs.rsi = a.b.stream := rsi_4
  have rsi_6 : u6.regs.rsi = a.b.stream := rsi_5
  have rsi_7 : u7.regs.rsi = a.b.stream := rsi_6
  have rdx_1 : u1.regs.rdx = a.b.request := e.requestArg
  have rdx_2 : u2.regs.rdx = a.b.request := rdx_1
  have rdx_3 : u3.regs.rdx = a.b.request := rdx_2
  have rdx_4 : u4.regs.rdx = a.b.request := rdx_3
  have rdx_5 : u5.regs.rdx = a.b.request := rdx_4
  have rdx_6 : u6.regs.rdx = a.b.request := rdx_5
  have rdx_7 : u7.regs.rdx = a.b.request := rdx_6
  have rcx_1 : u1.regs.rcx = a.b.packet := e.packetArg
  have rcx_2 : u2.regs.rcx = a.b.packet := rcx_1
  have rcx_3 : u3.regs.rcx = a.b.packet := rcx_2
  have rcx_4 : u4.regs.rcx = a.b.packet := rcx_3
  have rcx_5 : u5.regs.rcx = a.b.packet := rcx_4
  have rcx_6 : u6.regs.rcx = a.b.packet := rcx_5
  have rcx_7 : u7.regs.rcx = a.b.packet := rcx_6
  have r8_1 : u1.regs.r8 = a.b.output := e.outputArg
  have r8_2 : u2.regs.r8 = a.b.output := r8_1
  have r8_3 : u3.regs.r8 = a.b.output := r8_2
  have r8_4 : u4.regs.r8 = a.b.output := r8_3
  have r8_5 : u5.regs.r8 = a.b.output := r8_4
  have r8_6 : u6.regs.r8 = a.b.output := r8_5
  have r8_7 : u7.regs.r8 = a.b.output := r8_6
  have r9_1 : u1.regs.r9 = a.b.report := e.reportArg
  have r9_2 : u2.regs.r9 = a.b.report := r9_1
  have r9_3 : u3.regs.r9 = a.b.report := r9_2
  have r9_4 : u4.regs.r9 = a.b.report := r9_3
  have r9_5 : u5.regs.r9 = a.b.report := r9_4
  have r9_6 : u6.regs.r9 = a.b.report := r9_5
  have r9_7 : u7.regs.r9 = a.b.report := r9_6
  refine ⟨u7,.append r0 (.block tail (initScope e)),f7,b6,?_,p7,
    rdi_7,rsi_7,rdx_7,rcx_7,r8_7,r9_7,live6,e.direction,?_⟩
  · change a.initial.regs.rsp-8-8-8-8-8-8-136 = _
    rw [e.stack,Buffers.fp,fs]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · exact (ambient7 u6).trans ((ambient6 u5).trans ((ambient5 u4).trans
      ((ambient4 u3).trans ((ambient3 u2).trans ((ambient2 u1).trans (ambient1 a.initial))))))

end Quic.StreamFrame.X86_64
