import Proofs.QuicPacketBuildX86InputSites
import Proofs.QuicPacketBuildX86Prologue

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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
   ⟨b.entry+17,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+20,3,[]⟩,
   ⟨b.entry+23,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+27,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+31,3,[]⟩,
   ⟨b.entry+34,3,[]⟩,
   ⟨b.entry+37,5,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+42,5,[]⟩,
   ⟨b.entry+47,5,[]⟩]

theorem prepareScope (e : Loaded l a) : Scoped os.profile a.b (prepareLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 14)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 23)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 27)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 31)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 37)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 80,8)) (g.cellWrite (i := 80) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 42)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 47)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem loadInputs (e : Loaded l a) (c : Children Cpu) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b [⟨a.b.entry+14,3,[]⟩,
        ⟨a.b.entry+17,3,[(.read,a.b.request,8)]⟩,
        ⟨a.b.entry+20,3,[]⟩,
        ⟨a.b.entry+23,4,[(.read,a.b.request+8,8)]⟩,
        ⟨a.b.entry+27,4,[(.read,a.b.request+16,8)]⟩] s t ∧
      Framed a t ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
      t.regs.rsp = a.b.fp os.profile ∧ t.rip = a.b.entry + 31 ∧
      t.regs.r15 = a.b.arena ∧ t.regs.rdx = a.b.output ∧ t.regs.rcx = a.b.packet ∧
      t.ms = none ∧ t.flags.df = false ∧
      Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial ∧
      t.regs.rbx = a.b.connection ∧ t.regs.rbp = BitVec.ofNat 64 a.b.space ∧
      t.regs.r12 = BitVec.ofNat 64 a.b.start := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,output,packet,live,df,amb⟩ := prologue e c
  have g := e.geometry
  let u1 := inst14 u0
  have r0 := at_inst14 (s := u0) e f0 live p0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry+17 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst17 u1
  have loc0 : u1.regs.rsi = a.b.request := by
    change u0.regs.rsi = _
    rw [request]
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have val0 : u1.mem.readSize .q (u1.regs.rsi) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc0,read_word _ _ fit0]
    exact bank.conn g e.fields (read_word _ _ fit0)
  have r1 := at_inst17 (s := u1) e f1 live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,3,[(.read,u1.regs.rsi,8)]⟩] u1 u2 at r1
  rw [p1,loc0] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry+20 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst20 u2
  have r2 := at_inst20 (s := u2) e f2 live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry+23 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst23 u3
  have loc8 : u3.regs.rsi+8 = a.b.request+8 := by
    change u0.regs.rsi+8 = _
    rw [request]
  have fit8 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have val8 : u3.mem.readSize .q (u3.regs.rsi+8) = BitVec.ofNat 64 a.b.space := by
    rw [loc8,read_word _ _ fit8]
    exact bank.space g e.fields (read_word _ _ fit8)
  have r3 := at_inst23 (s := u3) e f3 live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.read,u3.regs.rsi+8,8)]⟩] u3 u4 at r3
  rw [p3,loc8] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry+27 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst27 u4
  have loc16 : u4.regs.rsi+16 = a.b.request+16 := by
    change u0.regs.rsi+16 = _
    rw [request]
  have fit16 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have val16 : u4.mem.readSize .q (u4.regs.rsi+16) = BitVec.ofNat 64 a.b.start := by
    rw [loc16,read_word _ _ fit16]
    exact bank.startOffset g e.fields (read_word _ _ fit16)
  have r4 := at_inst27 (s := u4) e f4 live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,4,[(.read,u4.regs.rsi+16,8)]⟩] u4 u5 at r4
  rw [p4,loc16] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry+31 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have conn : u5.regs.rbx = a.b.connection := by
    change u1.mem.readSize .q u1.regs.rsi + u0.regs.rdi = _
    rw [val0,arena,BitVec.add_comm];rfl
  exact ⟨u0,u5,beg,r0.append (r1.append (r2.append (r3.append r4))),
    f5,bank,sp,p5,arena,output,packet,live,df,amb,conn,val8,val16⟩

theorem prepare (e : Loaded l a) (c : Children Cpu) (k : SpaceID)
    (key : k.value = BitVec.ofNat 64 a.b.space) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b) s t ∧
      Active a t 52 (BitVec.ofNat 64 a.b.start) ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (spaceSlots a k) ∧
      t.regs.rdi = spaceIn os.profile a.b ∧ t.regs.rsi = spaceOut os.profile a.b := by
  obtain ⟨u0,u5,beg,rd,f5,bank,sp,p5,arena,output,packet,live,df,amb,conn,val8,val16⟩ := loadInputs e c
  have g := e.geometry
  have idx : spaceInOffset os.profile = 80 := by cases os <;> rfl
  have wr := g.cellWrite (i := 80) (by cases os <;> decide)
  let u6 := inst31 u5
  have r5 := at_inst31 (s := u5) e f5 live p5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.rip = a.b.entry+34 := by
    change u5.rip+3 = _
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
  have loc : u7.regs.rsp+80 = cell os.profile a.b 80 := by
    change u5.regs.rsp+80 = _
    rw [sp];rfl
  have arg : u7.regs.rbp = k.value := val8.trans key.symm
  have r7 := at_inst37 (s := u7) e f7 live p7
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r7
  change Path engine os.profile a.b [⟨u7.rip,5,[(.write,u7.regs.rsp+80,8)]⟩] u7 u8 at r7
  rw [p7,loc] at r7
  obtain ⟨f8,mem⟩ := store_at e f7 (t := u8) (w := k.value) wr (by rw [← loc,← arg];rfl)
  have pushed := bank.push (i := 80) (w := k.value) g
    (by cases os <;> decide) (by decide) (by simp [initialSlots,saved]) mem
  have p8 : u8.rip = a.b.entry+42 := by
    change u7.rip+5 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst42 u8
  have r8 := at_inst42 (s := u8) e f8 live p8
  change Path engine os.profile a.b [⟨u8.rip,5,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.rip = a.b.entry+47 := by
    change u8.rip+5 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst47 u9
  have r9 := at_inst47 (s := u9) e f9 live p9
  change Path engine os.profile a.b [⟨u9.rip,5,[]⟩] u9 u10 at r9
  rw [p9] at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.rip = a.b.entry+52 := by
    change u9.rip+5 = _
    rw [p9,BitVec.add_assoc];rfl
  refine ⟨u0,u10,beg,rd.append (r5.append (r6.append (r7.append (r8.append r9)))),
    ⟨f10,p10,sp,arena,packet,val8,conn,val16,output,live,df,amb⟩,?_,?_,?_⟩
  · rw [spaceSlots,idx];exact pushed
  · change u5.regs.rsp+80 = _
    rw [sp,spaceIn,idx];rfl
  · change u5.regs.rsp+88 = _
    rw [sp,spaceOut,idx];rfl

end Quic.PacketBuild.X86_64
