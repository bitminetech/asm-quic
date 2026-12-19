import Proofs.QuicTPReadX86Init
import Proofs.QuicTPReadInstalled

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def saved (s : Cpu) : List (Nat × Address) :=
  [(200,s.regs.r15),(208,s.regs.r14),(216,s.regs.r13),(224,s.regs.r12),(232,s.regs.rbp),(240,s.regs.rbx)]

def initialSlots (s : Cpu) : List (Nat × Address) :=
  limitSlots 96 {} ++ [(0,0)] ++ saved s

def initLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + 1,1,[(.write,cell p b 232,8)]⟩,
   ⟨b.entry + 2,2,[(.write,cell p b 224,8)]⟩,
   ⟨b.entry + 4,2,[(.write,cell p b 216,8)]⟩,
   ⟨b.entry + 6,2,[(.write,cell p b 208,8)]⟩,
   ⟨b.entry + 8,2,[(.write,cell p b 200,8)]⟩,
   ⟨b.entry + 10,7,[]⟩,
   ⟨b.entry + 17,3,[]⟩,
   ⟨b.entry + 20,3,[]⟩,
   ⟨b.entry + 23,5,[]⟩,
   ⟨b.entry + 28,8,[(.write,cell p b 0,8)]⟩,
   ⟨b.entry + 36,8,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry + 44,8,[(.write,cell p b 104,8)]⟩,
   ⟨b.entry + 52,8,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry + 60,8,[(.write,cell p b 120,8)]⟩,
   ⟨b.entry + 68,8,[(.write,cell p b 128,8)]⟩,
   ⟨b.entry + 76,8,[(.write,cell p b 136,8)]⟩,
   ⟨b.entry + 84,8,[(.write,cell p b 144,8)]⟩,
   ⟨b.entry + 92,8,[(.write,cell p b 152,8)]⟩,
   ⟨b.entry + 100,8,[(.write,cell p b 160,8)]⟩]

theorem initScope (e : Loaded l a) : Scoped os.profile a.b (initLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 248 := by cases os <;> rfl
  unfold initLog
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 232,8))
    (show writes os.profile a.b (cell os.profile a.b 232) 8 from
      .inr (g.frameWord (off := 232) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 224,8))
    (show writes os.profile a.b (cell os.profile a.b 224) 8 from
      .inr (g.frameWord (off := 224) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 216,8))
    (show writes os.profile a.b (cell os.profile a.b 216) 8 from
      .inr (g.frameWord (off := 216) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 208,8))
    (show writes os.profile a.b (cell os.profile a.b 208) 8 from
      .inr (g.frameWord (off := 208) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 2) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 200,8))
    (show writes os.profile a.b (cell os.profile a.b 200) 8 from
      .inr (g.frameWord (off := 200) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 7) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17) (w := 3) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 3) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23) (w := 5) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 0,8))
    (show writes os.profile a.b (cell os.profile a.b 0) 8 from
      .inr (g.frameWord (off := 0) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 96,8))
    (show writes os.profile a.b (cell os.profile a.b 96) 8 from
      .inr (g.frameWord (off := 96) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 104,8))
    (show writes os.profile a.b (cell os.profile a.b 104) 8 from
      .inr (g.frameWord (off := 104) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 112,8))
    (show writes os.profile a.b (cell os.profile a.b 112) 8 from
      .inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 60) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 120,8))
    (show writes os.profile a.b (cell os.profile a.b 120) 8 from
      .inr (g.frameWord (off := 120) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 68) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 128,8))
    (show writes os.profile a.b (cell os.profile a.b 128) 8 from
      .inr (g.frameWord (off := 128) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 76) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 136,8))
    (show writes os.profile a.b (cell os.profile a.b 136) 8 from
      .inr (g.frameWord (off := 136) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 144,8))
    (show writes os.profile a.b (cell os.profile a.b 144) 8 from
      .inr (g.frameWord (off := 144) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 92) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 152,8))
    (show writes os.profile a.b (cell os.profile a.b 152) 8 from
      .inr (g.frameWord (off := 152) (by rw [fs];decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 100) (w := 8) (by rw [size os];decide) (by decide) (singleAccess
    (x := (.write,cell os.profile a.b 160,8))
    (show writes os.profile a.b (cell os.profile a.b 160) 8 from
      .inr (g.frameWord (off := 160) (by rw [fs];decide) (by decide))))) ?_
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

private theorem ambient10 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init9 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient11 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init10 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient12 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init11 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient13 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init12 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient14 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init13 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient15 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init14 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient16 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init15 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient17 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init16 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient18 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init17 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient19 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init18 s) = Quic.HeapFree.X86_64.ambient s := rfl

private theorem ambient20 (s : Cpu) :
    Quic.HeapFree.X86_64.ambient (init19 s) = Quic.HeapFree.X86_64.ambient s := rfl

theorem prologue (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
    t.regs.rsp = a.b.fp os.profile ∧ t.rip = a.b.entry + 108 ∧
    t.regs.rbx = a.b.connection ∧ t.regs.r12 = a.b.start ∧ t.regs.r13 = a.b.stop ∧
    t.regs.rbp = a.b.stage os.profile ∧ t.ms = none ∧ t.flags.df = false ∧
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial := by
  let u1 := Quic.TPWrite.X86_64.op53 a.initial
  have g := e.geometry
  have fs : frame os.profile = 248 := by cases os <;> rfl
  have b0 := Installed.start os.profile a.b (bytes a.initial.mem)
  obtain ⟨r0,f1,sp1,p1,m0⟩ := beginFrame e c
  change Framed a u1 at f1
  change u1.rip = a.b.entry + 1 at p1
  have z0 : a.b.sp - 8 = cell os.profile a.b 240 := by
    rw [cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  rw [z0] at m0
  have b1 := b0.push g (i := 240) (u := bytes u1.mem)
    (by rw [fs];decide) (by decide) (by simp) m0
  let u2 := init1 u1
  have a1 : u1.regs.rsp-8 = cell os.profile a.b 232 := by
    change a.initial.regs.rsp-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok1_0 : writes os.profile a.b (cell os.profile a.b 232) 8 :=
    .inr (g.frameWord (off := 232) (by rw [fs];decide) (by decide))
  have live1 : u1.ms = none := e.live
  have r1 := atInit1 e f1 live1 p1
  change Path engine os.profile a.b [⟨u1.rip,1,[(.write,u1.regs.rsp-8,8)]⟩] u1 u2 at r1
  rw [p1,a1] at r1
  obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := a.initial.regs.rbp) ok1_0 (by rw [← a1];rfl)
  have b2 := b1.push g (i := 232) (by rw [fs];decide) (by decide) (by simp) m1
  have p2 : u2.rip = a.b.entry + 2 := by
    change u1.rip + 1 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := init2 u2
  have a2 : u2.regs.rsp-8 = cell os.profile a.b 224 := by
    change a.initial.regs.rsp-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok2_0 : writes os.profile a.b (cell os.profile a.b 224) 8 :=
    .inr (g.frameWord (off := 224) (by rw [fs];decide) (by decide))
  have live2 : u2.ms = none := live1
  have r2 := atInit2 e f2 live2 p2
  change Path engine os.profile a.b [⟨u2.rip,2,[(.write,u2.regs.rsp-8,8)]⟩] u2 u3 at r2
  rw [p2,a2] at r2
  obtain ⟨f3,m2⟩ := store_at e f2 (t := u3) (w := a.initial.regs.r12) ok2_0 (by rw [← a2];rfl)
  have b3 := b2.push g (i := 224) (by rw [fs];decide) (by decide) (by simp) m2
  have p3 : u3.rip = a.b.entry + 4 := by
    change u2.rip + 2 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := init3 u3
  have a3 : u3.regs.rsp-8 = cell os.profile a.b 216 := by
    change a.initial.regs.rsp-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok3_0 : writes os.profile a.b (cell os.profile a.b 216) 8 :=
    .inr (g.frameWord (off := 216) (by rw [fs];decide) (by decide))
  have live3 : u3.ms = none := live2
  have r3 := atInit3 e f3 live3 p3
  change Path engine os.profile a.b [⟨u3.rip,2,[(.write,u3.regs.rsp-8,8)]⟩] u3 u4 at r3
  rw [p3,a3] at r3
  obtain ⟨f4,m3⟩ := store_at e f3 (t := u4) (w := a.initial.regs.r13) ok3_0 (by rw [← a3];rfl)
  have b4 := b3.push g (i := 216) (by rw [fs];decide) (by decide) (by simp) m3
  have p4 : u4.rip = a.b.entry + 6 := by
    change u3.rip + 2 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := init4 u4
  have a4 : u4.regs.rsp-8 = cell os.profile a.b 208 := by
    change a.initial.regs.rsp-8-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok4_0 : writes os.profile a.b (cell os.profile a.b 208) 8 :=
    .inr (g.frameWord (off := 208) (by rw [fs];decide) (by decide))
  have live4 : u4.ms = none := live3
  have r4 := atInit4 e f4 live4 p4
  change Path engine os.profile a.b [⟨u4.rip,2,[(.write,u4.regs.rsp-8,8)]⟩] u4 u5 at r4
  rw [p4,a4] at r4
  obtain ⟨f5,m4⟩ := store_at e f4 (t := u5) (w := a.initial.regs.r14) ok4_0 (by rw [← a4];rfl)
  have b5 := b4.push g (i := 208) (by rw [fs];decide) (by decide) (by simp) m4
  have p5 : u5.rip = a.b.entry + 8 := by
    change u4.rip + 2 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := init5 u5
  have a5 : u5.regs.rsp-8 = cell os.profile a.b 200 := by
    change a.initial.regs.rsp-8-8-8-8-8-8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok5_0 : writes os.profile a.b (cell os.profile a.b 200) 8 :=
    .inr (g.frameWord (off := 200) (by rw [fs];decide) (by decide))
  have live5 : u5.ms = none := live4
  have r5 := atInit5 e f5 live5 p5
  change Path engine os.profile a.b [⟨u5.rip,2,[(.write,u5.regs.rsp-8,8)]⟩] u5 u6 at r5
  rw [p5,a5] at r5
  obtain ⟨f6,m5⟩ := store_at e f5 (t := u6) (w := a.initial.regs.r15) ok5_0 (by rw [← a5];rfl)
  have b6 := b5.push g (i := 200) (by rw [fs];decide) (by decide) (by simp) m5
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
  let u8 := init7 u7
  have live7 : u7.ms = none := live6
  have r7 := atInit7 e f7 live7 p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have f8 : Framed a u8 := f7.sameMem rfl
  have p8 : u8.rip = a.b.entry + 20 := by
    change u7.rip + 3 = _
    rw [p7,BitVec.add_assoc]; rfl
  let u9 := init8 u8
  have live8 : u8.ms = none := live7
  have r8 := atInit8 e f8 live8 p8
  change Path engine os.profile a.b [⟨u8.rip,3,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have f9 : Framed a u9 := f8.sameMem rfl
  have p9 : u9.rip = a.b.entry + 23 := by
    change u8.rip + 3 = _
    rw [p8,BitVec.add_assoc]; rfl
  let u10 := init9 u9
  have live9 : u9.ms = none := live8
  have r9 := atInit9 e f9 live9 p9
  change Path engine os.profile a.b [⟨u9.rip,5,[]⟩] u9 u10 at r9
  rw [p9] at r9
  have f10 : Framed a u10 := f9.sameMem rfl
  have p10 : u10.rip = a.b.entry + 28 := by
    change u9.rip + 5 = _
    rw [p9,BitVec.add_assoc]; rfl
  let u11 := init10 u10
  have a10 : u10.regs.rsp = cell os.profile a.b 0 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok10_0 : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (g.frameWord (off := 0) (by rw [fs];decide) (by decide))
  have live10 : u10.ms = none := live9
  have r10 := atInit10 e f10 live10 p10
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r10
  change Path engine os.profile a.b [⟨u10.rip,8,[(.write,u10.regs.rsp,8)]⟩] u10 u11 at r10
  rw [p10,a10] at r10
  obtain ⟨f11,m6⟩ := store_at e f10 (t := u11) (w := 0) ok10_0 (by rw [← a10];rfl)
  have b7 := b6.push g (i := 0) (by rw [fs];decide) (by decide) (by simp) m6
  have p11 : u11.rip = a.b.entry + 36 := by
    change u10.rip + 8 = _
    rw [p10,BitVec.add_assoc]; rfl
  let u12 := init11 u11
  have a11 : u11.regs.rbp = cell os.profile a.b 96 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok11_0 : writes os.profile a.b (cell os.profile a.b 96) 8 :=
    .inr (g.frameWord (off := 96) (by rw [fs];decide) (by decide))
  have live11 : u11.ms = none := live10
  have r11 := atInit11 e f11 live11 p11
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r11
  change Path engine os.profile a.b [⟨u11.rip,8,[(.write,u11.regs.rbp,8)]⟩] u11 u12 at r11
  rw [p11,a11] at r11
  obtain ⟨f12,m7⟩ := store_at e f11 (t := u12) (w := 0) ok11_0 (by rw [← a11];rfl)
  have b8 := b7.push g (i := 96) (by rw [fs];decide) (by decide) (by simp) m7
  have p12 : u12.rip = a.b.entry + 44 := by
    change u11.rip + 8 = _
    rw [p11,BitVec.add_assoc]; rfl
  let u13 := init12 u12
  have a12 : u12.regs.rbp+8 = cell os.profile a.b 104 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+8 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok12_0 : writes os.profile a.b (cell os.profile a.b 104) 8 :=
    .inr (g.frameWord (off := 104) (by rw [fs];decide) (by decide))
  have live12 : u12.ms = none := live11
  have r12 := atInit12 e f12 live12 p12
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r12
  change Path engine os.profile a.b [⟨u12.rip,8,[(.write,u12.regs.rbp+8,8)]⟩] u12 u13 at r12
  rw [p12,a12] at r12
  obtain ⟨f13,m8⟩ := store_at e f12 (t := u13) (w := 65527) ok12_0 (by rw [← a12];rfl)
  have b9 := b8.push g (i := 104) (by rw [fs];decide) (by decide) (by simp) m8
  have p13 : u13.rip = a.b.entry + 52 := by
    change u12.rip + 8 = _
    rw [p12,BitVec.add_assoc]; rfl
  let u14 := init13 u13
  have a13 : u13.regs.rbp+16 = cell os.profile a.b 112 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+16 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok13_0 : writes os.profile a.b (cell os.profile a.b 112) 8 :=
    .inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide))
  have live13 : u13.ms = none := live12
  have r13 := atInit13 e f13 live13 p13
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r13
  change Path engine os.profile a.b [⟨u13.rip,8,[(.write,u13.regs.rbp+16,8)]⟩] u13 u14 at r13
  rw [p13,a13] at r13
  obtain ⟨f14,m9⟩ := store_at e f13 (t := u14) (w := 0) ok13_0 (by rw [← a13];rfl)
  have b10 := b9.push g (i := 112) (by rw [fs];decide) (by decide) (by simp) m9
  have p14 : u14.rip = a.b.entry + 60 := by
    change u13.rip + 8 = _
    rw [p13,BitVec.add_assoc]; rfl
  let u15 := init14 u14
  have a14 : u14.regs.rbp+24 = cell os.profile a.b 120 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+24 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok14_0 : writes os.profile a.b (cell os.profile a.b 120) 8 :=
    .inr (g.frameWord (off := 120) (by rw [fs];decide) (by decide))
  have live14 : u14.ms = none := live13
  have r14 := atInit14 e f14 live14 p14
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r14
  change Path engine os.profile a.b [⟨u14.rip,8,[(.write,u14.regs.rbp+24,8)]⟩] u14 u15 at r14
  rw [p14,a14] at r14
  obtain ⟨f15,m10⟩ := store_at e f14 (t := u15) (w := 0) ok14_0 (by rw [← a14];rfl)
  have b11 := b10.push g (i := 120) (by rw [fs];decide) (by decide) (by simp) m10
  have p15 : u15.rip = a.b.entry + 68 := by
    change u14.rip + 8 = _
    rw [p14,BitVec.add_assoc]; rfl
  let u16 := init15 u15
  have a15 : u15.regs.rbp+32 = cell os.profile a.b 128 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+32 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok15_0 : writes os.profile a.b (cell os.profile a.b 128) 8 :=
    .inr (g.frameWord (off := 128) (by rw [fs];decide) (by decide))
  have live15 : u15.ms = none := live14
  have r15 := atInit15 e f15 live15 p15
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r15
  change Path engine os.profile a.b [⟨u15.rip,8,[(.write,u15.regs.rbp+32,8)]⟩] u15 u16 at r15
  rw [p15,a15] at r15
  obtain ⟨f16,m11⟩ := store_at e f15 (t := u16) (w := 0) ok15_0 (by rw [← a15];rfl)
  have b12 := b11.push g (i := 128) (by rw [fs];decide) (by decide) (by simp) m11
  have p16 : u16.rip = a.b.entry + 76 := by
    change u15.rip + 8 = _
    rw [p15,BitVec.add_assoc]; rfl
  let u17 := init16 u16
  have a16 : u16.regs.rbp+40 = cell os.profile a.b 136 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+40 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok16_0 : writes os.profile a.b (cell os.profile a.b 136) 8 :=
    .inr (g.frameWord (off := 136) (by rw [fs];decide) (by decide))
  have live16 : u16.ms = none := live15
  have r16 := atInit16 e f16 live16 p16
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r16
  change Path engine os.profile a.b [⟨u16.rip,8,[(.write,u16.regs.rbp+40,8)]⟩] u16 u17 at r16
  rw [p16,a16] at r16
  obtain ⟨f17,m12⟩ := store_at e f16 (t := u17) (w := 0) ok16_0 (by rw [← a16];rfl)
  have b13 := b12.push g (i := 136) (by rw [fs];decide) (by decide) (by simp) m12
  have p17 : u17.rip = a.b.entry + 84 := by
    change u16.rip + 8 = _
    rw [p16,BitVec.add_assoc]; rfl
  let u18 := init17 u17
  have a17 : u17.regs.rbp+48 = cell os.profile a.b 144 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+48 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok17_0 : writes os.profile a.b (cell os.profile a.b 144) 8 :=
    .inr (g.frameWord (off := 144) (by rw [fs];decide) (by decide))
  have live17 : u17.ms = none := live16
  have r17 := atInit17 e f17 live17 p17
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r17
  change Path engine os.profile a.b [⟨u17.rip,8,[(.write,u17.regs.rbp+48,8)]⟩] u17 u18 at r17
  rw [p17,a17] at r17
  obtain ⟨f18,m13⟩ := store_at e f17 (t := u18) (w := 3) ok17_0 (by rw [← a17];rfl)
  have b14 := b13.push g (i := 144) (by rw [fs];decide) (by decide) (by simp) m13
  have p18 : u18.rip = a.b.entry + 92 := by
    change u17.rip + 8 = _
    rw [p17,BitVec.add_assoc]; rfl
  let u19 := init18 u18
  have a18 : u18.regs.rbp+56 = cell os.profile a.b 152 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+56 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok18_0 : writes os.profile a.b (cell os.profile a.b 152) 8 :=
    .inr (g.frameWord (off := 152) (by rw [fs];decide) (by decide))
  have live18 : u18.ms = none := live17
  have r18 := atInit18 e f18 live18 p18
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r18
  change Path engine os.profile a.b [⟨u18.rip,8,[(.write,u18.regs.rbp+56,8)]⟩] u18 u19 at r18
  rw [p18,a18] at r18
  obtain ⟨f19,m14⟩ := store_at e f18 (t := u19) (w := 25000) ok18_0 (by rw [← a18];rfl)
  have b15 := b14.push g (i := 152) (by rw [fs];decide) (by decide) (by simp) m14
  have p19 : u19.rip = a.b.entry + 100 := by
    change u18.rip + 8 = _
    rw [p18,BitVec.add_assoc]; rfl
  let u20 := init19 u19
  have a19 : u19.regs.rbp+64 = cell os.profile a.b 160 := by
    change a.initial.regs.rsp-8-8-8-8-8-8-200+96+64 = _
    rw [e.stack,cell,Buffers.fp,fs]; simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have ok19_0 : writes os.profile a.b (cell os.profile a.b 160) 8 :=
    .inr (g.frameWord (off := 160) (by rw [fs];decide) (by decide))
  have live19 : u19.ms = none := live18
  have r19 := atInit19 e f19 live19 p19
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r19
  change Path engine os.profile a.b [⟨u19.rip,8,[(.write,u19.regs.rbp+64,8)]⟩] u19 u20 at r19
  rw [p19,a19] at r19
  obtain ⟨f20,m15⟩ := store_at e f19 (t := u20) (w := 2) ok19_0 (by rw [← a19];rfl)
  have b16 := b15.push g (i := 160) (by rw [fs];decide) (by decide) (by simp) m15
  have p20 : u20.rip = a.b.entry + 108 := by
    change u19.rip + 8 = _
    rw [p19,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (initLog os.profile a.b) u1 u20 :=
    r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18.append (r19))))))))))))))))))
  have rbx_1 : u1.regs.rbx = a.b.connection := e.connection
  have rbx_2 : u2.regs.rbx = a.b.connection := rbx_1
  have rbx_3 : u3.regs.rbx = a.b.connection := rbx_2
  have rbx_4 : u4.regs.rbx = a.b.connection := rbx_3
  have rbx_5 : u5.regs.rbx = a.b.connection := rbx_4
  have rbx_6 : u6.regs.rbx = a.b.connection := rbx_5
  have rbx_7 : u7.regs.rbx = a.b.connection := rbx_6
  have rbx_8 : u8.regs.rbx = a.b.connection := rbx_7
  have rbx_9 : u9.regs.rbx = a.b.connection := rbx_8
  have rbx_10 : u10.regs.rbx = a.b.connection := rbx_9
  have r12_1 : u1.regs.rdi = a.b.start := e.start
  have r12_2 : u2.regs.rdi = a.b.start := r12_1
  have r12_3 : u3.regs.rdi = a.b.start := r12_2
  have r12_4 : u4.regs.rdi = a.b.start := r12_3
  have r12_5 : u5.regs.rdi = a.b.start := r12_4
  have r12_6 : u6.regs.rdi = a.b.start := r12_5
  have r12_7 : u7.regs.rdi = a.b.start := r12_6
  have r12_8 : u8.regs.r12 = a.b.start := r12_7
  have r12_9 : u9.regs.r12 = a.b.start := r12_8
  have r12_10 : u10.regs.r12 = a.b.start := r12_9
  have r13_1 : u1.regs.rsi = a.b.stop := e.stop
  have r13_2 : u2.regs.rsi = a.b.stop := r13_1
  have r13_3 : u3.regs.rsi = a.b.stop := r13_2
  have r13_4 : u4.regs.rsi = a.b.stop := r13_3
  have r13_5 : u5.regs.rsi = a.b.stop := r13_4
  have r13_6 : u6.regs.rsi = a.b.stop := r13_5
  have r13_7 : u7.regs.rsi = a.b.stop := r13_6
  have r13_8 : u8.regs.rsi = a.b.stop := r13_7
  have r13_9 : u9.regs.r13 = a.b.stop := r13_8
  have r13_10 : u10.regs.r13 = a.b.stop := r13_9
  have regs : u20.regs = u10.regs := rfl
  refine ⟨u20,.append r0 (.block tail (initScope e)),f20,b16,?_,p20,
    by rw [regs]; exact rbx_10,by rw [regs]; exact r12_10,by rw [regs]; exact r13_10,
    ?_,live19,e.direction,?_⟩
  · change a.initial.regs.rsp-8-8-8-8-8-8-200 = _
    rw [e.stack,Buffers.fp,fs];simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change a.initial.regs.rsp-8-8-8-8-8-8-200+96 = _
    have st : stageOffset os.profile = 96 := by cases os <;> rfl
    rw [e.stack,Buffers.stage,Buffers.fp,fs,st];simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

  · exact (ambient20 u19).trans ((ambient19 u18).trans ((ambient18 u17).trans ((ambient17 u16).trans ((ambient16 u15).trans ((ambient15 u14).trans ((ambient14 u13).trans ((ambient13 u12).trans ((ambient12 u11).trans ((ambient11 u10).trans ((ambient10 u9).trans ((ambient9 u8).trans ((ambient8 u7).trans ((ambient7 u6).trans ((ambient6 u5).trans ((ambient5 u4).trans ((ambient4 u3).trans ((ambient3 u2).trans ((ambient2 u1).trans (ambient1 a.initial)))))))))))))))))))

end Quic.TPRead.X86_64
