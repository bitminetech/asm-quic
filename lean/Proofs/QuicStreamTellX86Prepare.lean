import Proofs.QuicStreamTellReadWord
import Proofs.QuicStreamTellX86InputSites
import Proofs.QuicStreamTellX86Prologue

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def prepareLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+14,3,[]⟩,
   ⟨b.entry+17,3,[]⟩,
   ⟨b.entry+20,4,[(.write,cell p b 0,8)]⟩,
   ⟨b.entry+24,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+27,3,[]⟩,
   ⟨b.entry+30,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+34,3,[]⟩,
   ⟨b.entry+37,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+41,5,[(.write,cell p b 24,8)]⟩]

theorem prepareScope (e : Loaded l a) : Scoped os.profile a.b (prepareLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 14)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8)) (g.cellWrite (i := 0) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 24)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 27)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 37)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 41)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 24,8)) (g.cellWrite (i := 24) (by cases os <;> decide)))) ?_
  exact .empty

def staged (a : Invocation os) :=
  (24, BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve) :: (0,a.b.freed) :: initialSlots a.initial

theorem prepare (e : Loaded l a) (c : Children Cpu) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (staged a) ∧
      Framed a t ∧ t.regs.rsp = a.b.fp os.profile ∧ t.rip = a.b.entry + 46 ∧
      t.regs.r15 = a.b.arena ∧ t.regs.r14 = a.b.actions ∧
      t.regs.rbx = a.b.connection ∧ t.regs.rbp = a.b.stream ∧
      t.ms = none ∧ t.flags.df = false ∧
      Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,actions,freed,live,df,amb⟩ := prologue e c
  have g := e.geometry
  obtain ⟨inputs⟩ := e.fields
  let u1 := inst14 u0
  have r0 := at_inst14 (s := u0) e f0 live p0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry+17 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst17 u1
  have r1 := at_inst17 (s := u1) e f1 live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry+20 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst20 u2
  have addr2 : u2.regs.rsp = cell os.profile a.b 0 := by
    change u0.regs.rsp = _
    rw [sp]
    simp [cell]
  have wr2 := g.cellWrite (i := 0) (by cases os <;> decide)
  have r2 := at_inst20 (s := u2) e f2 live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.write,u2.regs.rsp,8)]⟩] u2 u3 at r2
  rw [p2,addr2] at r2
  have src2 : u2.regs.rcx = a.b.freed := freed
  obtain ⟨f3,m2⟩ := store_at e f2 (t := u3) (w := a.b.freed) wr2
    (by rw [← addr2, ← src2]; rfl)
  have bank1 := bank.push g (i := 0) (by cases os <;> decide) (by decide)
    (by simp [initialSlots,saved]) m2
  have p3 : u3.rip = a.b.entry+24 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst24 u3
  have loc0 : u3.regs.rsi = a.b.request := by
    change u0.regs.rsi = _
    rw [request]
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have val0 : u3.mem.readSize .q (u3.regs.rsi) = BitVec.ofNat 64 a.b.layout.conn := by
    rw [loc0,read_word _ _ fit0]
    exact bank1.conn g inputs
  have r3 := at_inst24 (s := u3) e f3 live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,3,[(.read,u3.regs.rsi,8)]⟩] u3 u4 at r3
  rw [p3,loc0] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry+27 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst27 u4
  have r4 := at_inst27 (s := u4) e f4 live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry+30 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst30 u5
  have loc8 : u5.regs.rsi+8 = a.b.request+8 := by
    change u0.regs.rsi+8 = _
    rw [request]
  have fit8 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have val8 : u5.mem.readSize .q (u5.regs.rsi+8) = BitVec.ofNat 64 a.b.layout.stream := by
    rw [loc8,read_word _ _ fit8]
    exact bank1.slot g inputs
  have r5 := at_inst30 (s := u5) e f5 live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,4,[(.read,u5.regs.rsi+8,8)]⟩] u5 u6 at r5
  rw [p5,loc8] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry+34 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst34 u6
  have r6 := at_inst34 (s := u6) e f6 live p6
  change Path engine os.profile a.b [⟨u6.rip,3,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.rip = a.b.entry+37 := by
    change u6.rip+3 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst37 u7
  have loc16 : u7.regs.rsi+16 = a.b.request+16 := by
    change u0.regs.rsi+16 = _
    rw [request]
  have fit16 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have val16 : u7.mem.readSize .q (u7.regs.rsi+16) = BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve := by
    rw [loc16,read_word _ _ fit16]
    exact bank1.reserve g
  have r7 := at_inst37 (s := u7) e f7 live p7
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r7
  change Path engine os.profile a.b [⟨u7.rip,4,[(.read,u7.regs.rsi+16,8)]⟩] u7 u8 at r7
  rw [p7,loc16] at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.rip = a.b.entry+41 := by
    change u7.rip+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst41 u8
  have addr8 : u8.regs.rsp+24 = cell os.profile a.b 24 := by
    change u0.regs.rsp+24 = _
    rw [sp]
    rfl
  have wr8 := g.cellWrite (i := 24) (by cases os <;> decide)
  have r8 := at_inst41 (s := u8) e f8 live p8
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r8
  change Path engine os.profile a.b [⟨u8.rip,5,[(.write,u8.regs.rsp+24,8)]⟩] u8 u9 at r8
  rw [p8,addr8] at r8
  have src8 : u8.regs.rax = BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve := val16
  obtain ⟨f9,m8⟩ := store_at e f8 (t := u9) (w := BitVec.ofNat 64 (readRequest a.b (bytes a.initial.mem)).reserve) wr8
    (by rw [← addr8, ← src8]; rfl)
  have done := bank1.push g (i := 24) (by cases os <;> decide) (by decide)
    (by simp [initialSlots,saved]) m8
  have p9 : u9.rip = a.b.entry+46 := by
    change u8.rip+5 = _
    rw [p8,BitVec.add_assoc];rfl
  have conn : u9.regs.rbx = a.b.connection := by
    change u3.mem.readSize .q u3.regs.rsi + u0.regs.rdi = _
    rw [val0,arena,BitVec.add_comm];rfl
  have stream : u9.regs.rbp = a.b.stream := by
    change u5.mem.readSize .q (u5.regs.rsi+8) + u0.regs.rdi = _
    rw [val8,arena,BitVec.add_comm];rfl
  exact ⟨u0,u9,beg,r0.append (r1.append (r2.append (r3.append (r4.append
    (r5.append (r6.append (r7.append r8))))))),done,f9,sp,p9,
    arena,actions,conn,stream,live,df,amb⟩

end Quic.StreamTell.X86_64
