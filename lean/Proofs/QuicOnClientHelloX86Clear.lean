import Proofs.QuicOnClientHelloX86Error

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

def clearSlots (s : Cpu) : List (Nat × Address) :=
  (24,0)::(8,0)::(0,0)::saved s

def clearLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+19,4,[(.write,cell p b 0,8)]⟩,
   ⟨b.entry+23,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+28,5,[(.write,cell p b 24,8)]⟩]

def opening (p : Profile) (b : Buffers) := (firstEvent b :: initLog p b) ++ clearLog p b

theorem cleared (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      ((opening os.profile a.b).map Observation.step) a.initial t ∧
    Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (clearSlots a.initial) ∧
    t.regs.rsp = a.b.fp os.profile ∧ t.rip = a.b.entry + 33 ∧
    t.regs.rbx = a.b.connection ∧ t.regs.rdi = a.b.start ∧ t.regs.rsi = a.b.stop ∧ t.regs.r13 = a.b.stop ∧
    t.regs.r14 = a.b.work ∧ t.regs.rbp = a.b.tls ∧ t.regs.r15 = a.b.stateBase ∧
    t.regs.rax = 0 ∧ t.ms = none ∧ t.flags.df = false ∧
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial := by
  have g := e.geometry
  have sc : Scoped os.profile a.b (clearLog os.profile a.b) := by
    refine Scoped.cons (g.observed (d := 19) (w := 4) (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8))
      (show writes os.profile a.b (cell os.profile a.b 0) 8 from
        .inr (.inl (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))) ?_
    refine Scoped.cons (g.observed (d := 23) (w := 5) (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8))
      (show writes os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inl (g.frameWord (off := 8) (by cases os <;> decide) (by decide)))))) ?_
    refine Scoped.cons (g.observed (d := 28) (w := 5) (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 24,8))
      (show writes os.profile a.b (cell os.profile a.b 24) 8 from
        .inr (.inl (g.frameWord (off := 24) (by cases os <;> decide) (by decide)))))) ?_
    exact .empty
  obtain ⟨u0,init,f0,b0,sp,p0,conn,start,stop,limit,work,tls,base,zero,live,df,amb⟩ := prologue e c
  let u1 := inst19 u0
  have a0 : u0.regs.rsp = cell os.profile a.b 0 := by
    change u0.regs.rsp = _
    rw [sp,cell];simp
  have ok0 : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (.inl (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))
  have r0 := at_inst19 (s := u0) e f0 live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.write,u0.regs.rsp,8)]⟩] u0 u1 at r0
  rw [p0,a0] at r0
  obtain ⟨f1,m0⟩ := store_at e f0 (t := u1) (w := 0) ok0 (by rw [← a0,← zero];rfl)
  have b1 := b0.push g (i := 0) (by cases os <;> decide) (by decide)
    (by simp [initialSlots,saved]) m0
  have p1 : u1.rip = a.b.entry + 23 := by
    change u0.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst23 u1
  have a1 : u1.regs.rsp+8 = cell os.profile a.b 8 := by
    change u0.regs.rsp+8 = _
    rw [sp];rfl
  have ok1 : writes os.profile a.b (cell os.profile a.b 8) 8 :=
    .inr (.inl (g.frameWord (off := 8) (by cases os <;> decide) (by decide)))
  have r1 := at_inst23 (s := u1) e f1 live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+8,8)]⟩] u1 u2 at r1
  rw [p1,a1] at r1
  obtain ⟨f2,m1⟩ := store_at e f1 (t := u2) (w := 0) ok1 (by rw [← a1,← zero];rfl)
  have b2 := b1.push g (i := 8) (by cases os <;> decide) (by decide)
    (by simp [initialSlots,saved]) m1
  have p2 : u2.rip = a.b.entry + 28 := by
    change u1.rip + 5 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst28 u2
  have a2 : u2.regs.rsp+24 = cell os.profile a.b 24 := by
    change u0.regs.rsp+24 = _
    rw [sp];rfl
  have ok2 : writes os.profile a.b (cell os.profile a.b 24) 8 :=
    .inr (.inl (g.frameWord (off := 24) (by cases os <;> decide) (by decide)))
  have r2 := at_inst28 (s := u2) e f2 live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+24,8)]⟩] u2 u3 at r2
  rw [p2,a2] at r2
  obtain ⟨f3,m2⟩ := store_at e f2 (t := u3) (w := 0) ok2 (by rw [← a2,← zero];rfl)
  have b3 := b2.push g (i := 24) (by cases os <;> decide) (by decide)
    (by simp [initialSlots,saved]) m2
  have p3 : u3.rip = a.b.entry + 33 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (clearLog os.profile a.b) u0 u3 :=
    r0.append (r1.append r2)
  exact ⟨u3,init.append (.block path sc),f3,b3,sp,p3,conn,start,stop,limit,work,tls,base,zero,live,df,amb⟩

end Quic.OnClientHello.X86_64
