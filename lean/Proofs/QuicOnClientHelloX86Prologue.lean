import Proofs.QuicOnClientHelloX86Init
import Proofs.QuicOnClientHelloInstalled

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 11000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def saved (s : Cpu) : List (Nat × Address) :=
  [(104,s.regs.r15),(112,s.regs.r14),(120,s.regs.r13),(128,s.regs.r12),(136,s.regs.rbp),(144,s.regs.rbx)]

def initialSlots (s : Cpu) : List (Nat × Address) :=
  saved s

def initLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 1,1,[(.write,cell p b 136,8)]⟩,
   ⟨b.entry + 2,2,[(.write,cell p b 128,8)]⟩,
   ⟨b.entry + 4,2,[(.write,cell p b 120,8)]⟩,
   ⟨b.entry + 6,2,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry + 8,2,[(.write,cell p b 104,8)]⟩,
   ⟨b.entry + 10,4,[]⟩,
   ⟨b.entry + 14,3,[]⟩,
   ⟨b.entry + 17,2,[]⟩]

theorem initScope (e : Loaded l a) : Scoped os.profile a.b (initLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 152 := by cases os <;> rfl
  unfold initLog
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 136,8))
    (show writes os.profile a.b (cell os.profile a.b 136) 8 from
      .inr (.inl (g.frameWord (off := 136) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 128,8))
    (show writes os.profile a.b (cell os.profile a.b 128) 8 from
      .inr (.inl (g.frameWord (off := 128) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 120,8))
    (show writes os.profile a.b (cell os.profile a.b 120) 8 from
      .inr (.inl (g.frameWord (off := 120) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 112,8))
    (show writes os.profile a.b (cell os.profile a.b 112) 8 from
      .inr (.inl (g.frameWord (off := 112) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 104,8))
    (show writes os.profile a.b (cell os.profile a.b 104) 8 from
      .inr (.inl (g.frameWord (off := 104) (by rw [fs];decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 4) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 3) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17) (w := 2) (by rw [size os];decide) (by decide) noAccess) ?_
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

private theorem ambient8 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init7 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient9 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init8 s) = Quic.HeapFree.X86_64.ambient s := rfl

theorem prologue (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.regs.rsp = a.b.fp os.profile ∧ t.rip = a.b.entry + 19 ∧
    t.regs.rbx = a.b.connection ∧ t.regs.rdi = a.b.start ∧ t.regs.rsi = a.b.stop ∧ t.regs.r13 = a.b.stop ∧
    t.regs.r14 = a.b.work ∧ t.regs.rbp = a.b.tls ∧ t.regs.r15 = a.b.stateBase ∧
    t.regs.rax = 0 ∧ t.ms = none ∧ t.flags.df = false ∧
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial := by
  let u1 := Quic.TPWrite.X86_64.op53 a.initial
  have g := e.geometry
  have fs : frame os.profile = 152 := by cases os <;> rfl
  have b0 := Installed.start os.profile a.b (bytes a.initial.mem)
  obtain ⟨r0,f1,sp1,p1,m0⟩ := beginFrame e c
  change Framed a u1 at f1
  change u1.rip = a.b.entry + 1 at p1
  have z0 : a.b.sp - 8 = cell os.profile a.b 144 := by
    rw [cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  rw [z0] at m0
  have b1 := b0.push g (i := 144) (u := bytes u1.mem)
    (by rw [fs];decide) (by decide) (by simp) m0
  let u2 := init1 u1
  have a1 : u1.regs.rsp-8 = cell os.profile a.b 136 := by
    change a.initial.regs.rsp-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok1_0 : writes os.profile a.b (cell os.profile a.b 136) 8 :=
    .inr (.inl (g.frameWord (off := 136) (by rw [fs];decide) (by decide)))
  have live1 : u1.ms = none := e.live
  have r1 := atInit1 e f1 live1 p1
  change Path engine os.profile a.b [⟨u1.rip,1,[(.write,u1.regs.rsp-8,8)]⟩] u1 u2 at r1
  rw [p1,a1] at r1
  obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := a.initial.regs.rbp) ok1_0 (by rw [← a1];rfl)
  have b2 := b1.push g (i := 136) (by rw [fs];decide) (by decide) (by simp) m1
  have p2 : u2.rip = a.b.entry + 2 := by
    change u1.rip + 1 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := init2 u2
  have a2 : u2.regs.rsp-8 = cell os.profile a.b 128 := by
    change a.initial.regs.rsp-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok2_0 : writes os.profile a.b (cell os.profile a.b 128) 8 :=
    .inr (.inl (g.frameWord (off := 128) (by rw [fs];decide) (by decide)))
  have live2 : u2.ms = none := live1
  have r2 := atInit2 e f2 live2 p2
  change Path engine os.profile a.b [⟨u2.rip,2,[(.write,u2.regs.rsp-8,8)]⟩] u2 u3 at r2
  rw [p2,a2] at r2
  obtain ⟨f3,m2⟩ := store_at e f2 (t := u3) (w := a.initial.regs.r12) ok2_0 (by rw [← a2];rfl)
  have b3 := b2.push g (i := 128) (by rw [fs];decide) (by decide) (by simp) m2
  have p3 : u3.rip = a.b.entry + 4 := by
    change u2.rip + 2 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := init3 u3
  have a3 : u3.regs.rsp-8 = cell os.profile a.b 120 := by
    change a.initial.regs.rsp-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok3_0 : writes os.profile a.b (cell os.profile a.b 120) 8 :=
    .inr (.inl (g.frameWord (off := 120) (by rw [fs];decide) (by decide)))
  have live3 : u3.ms = none := live2
  have r3 := atInit3 e f3 live3 p3
  change Path engine os.profile a.b [⟨u3.rip,2,[(.write,u3.regs.rsp-8,8)]⟩] u3 u4 at r3
  rw [p3,a3] at r3
  obtain ⟨f4,m3⟩ := store_at e f3 (t := u4) (w := a.initial.regs.r13) ok3_0 (by rw [← a3];rfl)
  have b4 := b3.push g (i := 120) (by rw [fs];decide) (by decide) (by simp) m3
  have p4 : u4.rip = a.b.entry + 6 := by
    change u3.rip + 2 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := init4 u4
  have a4 : u4.regs.rsp-8 = cell os.profile a.b 112 := by
    change a.initial.regs.rsp-8-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok4_0 : writes os.profile a.b (cell os.profile a.b 112) 8 :=
    .inr (.inl (g.frameWord (off := 112) (by rw [fs];decide) (by decide)))
  have live4 : u4.ms = none := live3
  have r4 := atInit4 e f4 live4 p4
  change Path engine os.profile a.b [⟨u4.rip,2,[(.write,u4.regs.rsp-8,8)]⟩] u4 u5 at r4
  rw [p4,a4] at r4
  obtain ⟨f5,m4⟩ := store_at e f4 (t := u5) (w := a.initial.regs.r14) ok4_0 (by rw [← a4];rfl)
  have b5 := b4.push g (i := 112) (by rw [fs];decide) (by decide) (by simp) m4
  have p5 : u5.rip = a.b.entry + 8 := by
    change u4.rip + 2 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := init5 u5
  have a5 : u5.regs.rsp-8 = cell os.profile a.b 104 := by
    change a.initial.regs.rsp-8-8-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok5_0 : writes os.profile a.b (cell os.profile a.b 104) 8 :=
    .inr (.inl (g.frameWord (off := 104) (by rw [fs];decide) (by decide)))
  have live5 : u5.ms = none := live4
  have r5 := atInit5 e f5 live5 p5
  change Path engine os.profile a.b [⟨u5.rip,2,[(.write,u5.regs.rsp-8,8)]⟩] u5 u6 at r5
  rw [p5,a5] at r5
  obtain ⟨f6,m5⟩ := store_at e f5 (t := u6) (w := a.initial.regs.r15) ok5_0 (by rw [← a5];rfl)
  have b6 := b5.push g (i := 104) (by rw [fs];decide) (by decide) (by simp) m5
  have p6 : u6.rip = a.b.entry + 10 := by
    change u5.rip + 2 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := init6 u6
  have live6 : u6.ms = none := live5
  have r6 := atInit6 e f6 live6 p6
  change Path engine os.profile a.b [⟨u6.rip,4,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have f7 : Framed a u7 := f6.sameMem rfl
  have p7 : u7.rip = a.b.entry + 14 := by
    change u6.rip + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  let u8 := init7 u7
  have live7 : u7.ms = none := live6
  have r7 := atInit7 e f7 live7 p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have f8 : Framed a u8 := f7.sameMem rfl
  have p8 : u8.rip = a.b.entry + 17 := by
    change u7.rip + 3 = _
    rw [p7,BitVec.add_assoc]; rfl
  let u9 := init8 u8
  have live8 : u8.ms = none := live7
  have r8 := atInit8 e f8 live8 p8
  change Path engine os.profile a.b [⟨u8.rip,2,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have f9 : Framed a u9 := f8.sameMem rfl
  have p9 : u9.rip = a.b.entry + 19 := by
    change u8.rip + 2 = _
    rw [p8,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (initLog os.profile a.b) u1 u9 :=
    r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append r8))))))
  have rbx_1 : u1.regs.rbx = a.b.connection := e.connection
  have rbx_2 : u2.regs.rbx = a.b.connection := rbx_1
  have rbx_3 : u3.regs.rbx = a.b.connection := rbx_2
  have rbx_4 : u4.regs.rbx = a.b.connection := rbx_3
  have rbx_5 : u5.regs.rbx = a.b.connection := rbx_4
  have rbx_6 : u6.regs.rbx = a.b.connection := rbx_5
  have rbx_7 : u7.regs.rbx = a.b.connection := rbx_6
  have rbx_8 : u8.regs.rbx = a.b.connection := rbx_7
  have rbx_9 : u9.regs.rbx = a.b.connection := rbx_8
  have rdi_1 : u1.regs.rdi = a.b.start := e.start
  have rdi_2 : u2.regs.rdi = a.b.start := rdi_1
  have rdi_3 : u3.regs.rdi = a.b.start := rdi_2
  have rdi_4 : u4.regs.rdi = a.b.start := rdi_3
  have rdi_5 : u5.regs.rdi = a.b.start := rdi_4
  have rdi_6 : u6.regs.rdi = a.b.start := rdi_5
  have rdi_7 : u7.regs.rdi = a.b.start := rdi_6
  have rdi_8 : u8.regs.rdi = a.b.start := rdi_7
  have rdi_9 : u9.regs.rdi = a.b.start := rdi_8
  have rsi_1 : u1.regs.rsi = a.b.stop := e.stop
  have rsi_2 : u2.regs.rsi = a.b.stop := rsi_1
  have rsi_3 : u3.regs.rsi = a.b.stop := rsi_2
  have rsi_4 : u4.regs.rsi = a.b.stop := rsi_3
  have rsi_5 : u5.regs.rsi = a.b.stop := rsi_4
  have rsi_6 : u6.regs.rsi = a.b.stop := rsi_5
  have rsi_7 : u7.regs.rsi = a.b.stop := rsi_6
  have rsi_8 : u8.regs.rsi = a.b.stop := rsi_7
  have rsi_9 : u9.regs.rsi = a.b.stop := rsi_8
  have r13_1 : u1.regs.rsi = a.b.stop := e.stop
  have r13_2 : u2.regs.rsi = a.b.stop := r13_1
  have r13_3 : u3.regs.rsi = a.b.stop := r13_2
  have r13_4 : u4.regs.rsi = a.b.stop := r13_3
  have r13_5 : u5.regs.rsi = a.b.stop := r13_4
  have r13_6 : u6.regs.rsi = a.b.stop := r13_5
  have r13_7 : u7.regs.rsi = a.b.stop := r13_6
  have r13_8 : u8.regs.r13 = a.b.stop := r13_7
  have r13_9 : u9.regs.r13 = a.b.stop := r13_8
  have r14_1 : u1.regs.r14 = a.b.work := e.work
  have r14_2 : u2.regs.r14 = a.b.work := r14_1
  have r14_3 : u3.regs.r14 = a.b.work := r14_2
  have r14_4 : u4.regs.r14 = a.b.work := r14_3
  have r14_5 : u5.regs.r14 = a.b.work := r14_4
  have r14_6 : u6.regs.r14 = a.b.work := r14_5
  have r14_7 : u7.regs.r14 = a.b.work := r14_6
  have r14_8 : u8.regs.r14 = a.b.work := r14_7
  have r14_9 : u9.regs.r14 = a.b.work := r14_8
  have rbp_1 : u1.regs.rbp = a.b.tls := e.tls
  have rbp_2 : u2.regs.rbp = a.b.tls := rbp_1
  have rbp_3 : u3.regs.rbp = a.b.tls := rbp_2
  have rbp_4 : u4.regs.rbp = a.b.tls := rbp_3
  have rbp_5 : u5.regs.rbp = a.b.tls := rbp_4
  have rbp_6 : u6.regs.rbp = a.b.tls := rbp_5
  have rbp_7 : u7.regs.rbp = a.b.tls := rbp_6
  have rbp_8 : u8.regs.rbp = a.b.tls := rbp_7
  have rbp_9 : u9.regs.rbp = a.b.tls := rbp_8
  have r15_1 : u1.regs.r15 = a.b.stateBase := e.stateBase
  have r15_2 : u2.regs.r15 = a.b.stateBase := r15_1
  have r15_3 : u3.regs.r15 = a.b.stateBase := r15_2
  have r15_4 : u4.regs.r15 = a.b.stateBase := r15_3
  have r15_5 : u5.regs.r15 = a.b.stateBase := r15_4
  have r15_6 : u6.regs.r15 = a.b.stateBase := r15_5
  have r15_7 : u7.regs.r15 = a.b.stateBase := r15_6
  have r15_8 : u8.regs.r15 = a.b.stateBase := r15_7
  have r15_9 : u9.regs.r15 = a.b.stateBase := r15_8
  refine ⟨u9,.append r0 (.block tail (initScope e)),f9,b6,?_,p9,
    rbx_9,rdi_9,rsi_9,r13_9,r14_9,rbp_9,r15_9,rfl,live8,e.direction,?_⟩
  · change a.initial.regs.rsp-8-8-8-8-8-8-104 = _
    rw [e.stack,Buffers.fp,fs]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · exact (ambient9 u8).trans ((ambient8 u7).trans ((ambient7 u6).trans
      ((ambient6 u5).trans ((ambient5 u4).trans ((ambient4 u3).trans
      ((ambient3 u2).trans ((ambient2 u1).trans (ambient1 a.initial))))))))

end Quic.OnClientHello.X86_64
