import Proofs.QuicStreamOutIndex
import Proofs.QuicStreamOutReadWord
import Proofs.QuicStreamOutX86IndexSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def indexSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+14,3,[]⟩,
   ⟨b.entry+17,3,[]⟩,
   ⟨b.entry+20,5,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+25,4,[(.read,b.request+32,8)]⟩,
   ⟨b.entry+29,3,[]⟩,
   ⟨b.entry+32,5,[(.write,cell p b 104,8)]⟩,
   ⟨b.entry+37,4,[(.read,b.request+24,8)]⟩,
   ⟨b.entry+41,3,[]⟩,
   ⟨b.entry+44,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+48,5,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+53,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+57,3,[]⟩,
   ⟨b.entry+60,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+63,3,[]⟩,
   ⟨b.entry+66,3,[]⟩,
   ⟨b.entry+69,3,[]⟩,
   ⟨b.entry+72,5,[(.write,cell p b 32,8)]⟩,
   ⟨b.entry+77,7,[]⟩,
   ⟨b.entry+84,5,[]⟩,
   ⟨b.entry+89,5,[]⟩]

theorem indexSetupScope (e : Loaded l a) : Scoped os.profile a.b (indexSetupLog os.profile a.b) := by
  have g := e.geometry
  have fs : frame os.profile = 168 := by cases os <;> rfl
  refine Scoped.cons (g.observed (d := 14)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 17)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 20)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 96,8)) (show writes os.profile a.b (cell os.profile a.b 96) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 96) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 25)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+32,8)) (show reads os.profile a.b (a.b.request+32) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 32) (w := 8) (by change 32 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 29)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 104,8)) (show writes os.profile a.b (cell os.profile a.b 104) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 104) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 37)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+24,8)) (show reads os.profile a.b (a.b.request+24) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 24) (w := 8) (by change 24 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 41)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 16) (w := 8) (by change 16 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (show writes os.profile a.b (cell os.profile a.b 112) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 53)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 8) (w := 8) (by change 8 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 57)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 0) (w := 8) (by change 0 + 8 ≤ 40;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 63)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 69)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (show writes os.profile a.b (cell os.profile a.b 32) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 77)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 89)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def indexSlots (a : Invocation os) : List (Nat × Address) :=
  (32,BitVec.ofNat 64 a.b.streamOffset)::(112,a.b.gate.spaceFlags.toBitVec)::(104,a.b.cursor)::(96,a.b.report)::saved a.initial

structure BeforeIndex (a : Invocation os) (t : Cpu) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + 94
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (indexSlots a)
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  packet : t.regs.r14 = a.b.packet
  stream : t.regs.rbp = a.b.stream
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.cursor
  limit : t.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  table : t.regs.rdi = tablePtr a.b
  input : t.regs.rsi = indexInput os.profile a.b
  output : t.regs.rdx = indexOutput os.profile a.b
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def indexPrefix (p : Profile) (b : Buffers) : List Event :=
  initLog p b ++ indexSetupLog p b

theorem indexSetup (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (indexPrefix os.profile a.b).map Observation.step)
      a.initial t ∧ BeforeIndex a t := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,packet,output,report,live,df,amb⟩ := prologue e c
  have g := e.geometry
  have fs : frame os.profile = 168 := by cases os <;> rfl
  have live0 := live
  have df0 := df
  have amb0 := amb
  let u1 := inst14 u0
  have r0 := at_inst14 e f0 live0 p0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have f1 : Framed a u1 := f0
  have live1 : u1.ms = none := live0
  have df1 : u1.flags.df = false := df0
  have amb1 : Quic.HeapFree.X86_64.ambient u1 = Quic.HeapFree.X86_64.ambient a.initial := amb0
  have p1 : u1.rip = a.b.entry + 17 := by
    change u0.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst17 u1
  have r1 := at_inst17 e f1 live1 p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have live2 : u2.ms = none := live1
  have df2 : u2.flags.df = false := df1
  have amb2 : Quic.HeapFree.X86_64.ambient u2 = Quic.HeapFree.X86_64.ambient a.initial := amb1
  have p2 : u2.rip = a.b.entry + 20 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst20 u2
  have loc2 : u2.regs.rsp+96 = cell os.profile a.b 96 := by
    change u0.regs.rsp+96 = _
    rw [sp]; rfl
  have wr2 : writes os.profile a.b (cell os.profile a.b 96) 8 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 96) (by rw [fs];decide) (by decide)))))
  have r2 := at_inst20 e f2 live2 p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+96,8)]⟩] u2 u3 at r2
  rw [p2,loc2] at r2
  obtain ⟨f3,mem2⟩ := store_at e f2 (t := u3) (w := a.b.report) wr2
    (by rw [← loc2,← report];rfl)
  have bank3 := bank.push (i := 96) (w := a.b.report) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem2
  have live3 : u3.ms = none := live2
  have df3 : u3.flags.df = false := df2
  have amb3 : Quic.HeapFree.X86_64.ambient u3 = Quic.HeapFree.X86_64.ambient a.initial := amb2
  have p3 : u3.rip = a.b.entry + 25 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst25 u3
  have loc3 : u3.regs.rsi+32 = a.b.request+32 := by
    change u0.regs.rsi+32 = _
    rw [request]
  have rd32 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+32) 8 := by
    simpa using g.requestRead (d := 32) (by decide)
  have fit32 : (a.b.request+32).toNat+8 ≤ 2^64 := subvalid g.args rd32
  have v32 : u3.mem.readSize .q (u3.regs.rsi+32) = BitVec.ofNat 64 a.b.q.skip := by
    rw [loc3,read_word _ _ fit32]
    exact bank3.skip g e.fields (read_word _ _ fit32)
  have r3 := at_inst25 e f3 live3 p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.read,u3.regs.rsi+32,8)]⟩] u3 u4 at r3
  rw [p3,loc3] at r3
  have f4 : Framed a u4 := f3
  have live4 : u4.ms = none := live3
  have df4 : u4.flags.df = false := df3
  have amb4 : Quic.HeapFree.X86_64.ambient u4 = Quic.HeapFree.X86_64.ambient a.initial := amb3
  have p4 : u4.rip = a.b.entry + 29 := by
    change u3.rip + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  have r154 : u4.regs.r15 = a.b.arena := arena
  have r144 : u4.regs.r14 = a.b.packet := packet
  have rsp4 : u4.regs.rsp = a.b.fp os.profile := sp
  have rsi4 : u4.regs.rsi = a.b.request := request
  have rcx4 : u4.regs.rcx = a.b.output := output
  have r124 : u4.regs.r12 = BitVec.ofNat 64 a.b.q.skip := v32
  have cells4 : Installed os.profile a.b (bytes a.initial.mem) (bytes u4.mem)
      ((96,a.b.report)::saved a.initial) := bank3
  clear_value u4
  let u5 := inst29 u4
  have r4 := at_inst29 e f4 live4 p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have live5 : u5.ms = none := live4
  have df5 : u5.flags.df = false := df4
  have amb5 : Quic.HeapFree.X86_64.ambient u5 = Quic.HeapFree.X86_64.ambient a.initial := amb4
  have p5 : u5.rip = a.b.entry + 32 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst32 u5
  have loc5 : u5.regs.rsp+104 = cell os.profile a.b 104 := by
    change u4.regs.rsp+104 = _
    rw [rsp4]; rfl
  have cur : u5.regs.r12 = a.b.cursor := by
    change u4.regs.r12 + u4.regs.rcx = _
    rw [r124,rcx4,BitVec.add_comm];rfl
  have wr5 : writes os.profile a.b (cell os.profile a.b 104) 8 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 104) (by rw [fs];decide) (by decide)))))
  have r5 := at_inst32 e f5 live5 p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.write,u5.regs.rsp+104,8)]⟩] u5 u6 at r5
  rw [p5,loc5] at r5
  obtain ⟨f6,mem5⟩ := store_at e f5 (t := u6) (w := a.b.cursor) wr5
    (by rw [← loc5,← cur];rfl)
  have bank6 := cells4.push (i := 104) (w := a.b.cursor) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem5
  have live6 : u6.ms = none := live5
  have df6 : u6.flags.df = false := df5
  have amb6 : Quic.HeapFree.X86_64.ambient u6 = Quic.HeapFree.X86_64.ambient a.initial := amb5
  have p6 : u6.rip = a.b.entry + 37 := by
    change u5.rip + 5 = _
    rw [p5,BitVec.add_assoc]; rfl
  let u7 := inst37 u6
  have loc6 : u6.regs.rsi+24 = a.b.request+24 := by
    change u4.regs.rsi+24 = _
    rw [rsi4]
  have rd24 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+24) 8 := by
    simpa using g.requestRead (d := 24) (by decide)
  have fit24 : (a.b.request+24).toNat+8 ≤ 2^64 := subvalid g.args rd24
  have v24 : u6.mem.readSize .q (u6.regs.rsi+24) = BitVec.ofNat 64 a.b.q.room := by
    rw [loc6,read_word _ _ fit24]
    exact bank6.room g e.fields (read_word _ _ fit24)
  have r6 := at_inst37 e f6 live6 p6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,4,[(.read,u6.regs.rsi+24,8)]⟩] u6 u7 at r6
  rw [p6,loc6] at r6
  have f7 : Framed a u7 := f6
  have live7 : u7.ms = none := live6
  have df7 : u7.flags.df = false := df6
  have amb7 : Quic.HeapFree.X86_64.ambient u7 = Quic.HeapFree.X86_64.ambient a.initial := amb6
  have p7 : u7.rip = a.b.entry + 41 := by
    change u6.rip + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  let u8 := inst41 u7
  have r7 := at_inst41 e f7 live7 p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have f8 : Framed a u8 := f7
  have live8 : u8.ms = none := live7
  have df8 : u8.flags.df = false := df7
  have amb8 : Quic.HeapFree.X86_64.ambient u8 = Quic.HeapFree.X86_64.ambient a.initial := amb7
  have p8 : u8.rip = a.b.entry + 44 := by
    change u7.rip + 3 = _
    rw [p7,BitVec.add_assoc]; rfl
  have r158 : u8.regs.r15 = a.b.arena := r154
  have r148 : u8.regs.r14 = a.b.packet := r144
  have rsp8 : u8.regs.rsp = a.b.fp os.profile := rsp4
  have rsi8 : u8.regs.rsi = a.b.request := rsi4
  have r128 : u8.regs.r12 = a.b.cursor := cur
  have r138 : u8.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room := by
    change u6.mem.readSize .q (u6.regs.rsi+24) + u5.regs.r12 = _
    rw [v24,cur,BitVec.add_comm]
  have cells8 : Installed os.profile a.b (bytes a.initial.mem) (bytes u8.mem)
      ((104,a.b.cursor)::(96,a.b.report)::saved a.initial) := bank6
  clear_value u8
  let u9 := inst44 u8
  have loc8 : u8.regs.rsi+16 = a.b.request+16 := by
    change u8.regs.rsi+16 = _
    rw [rsi8]
  have rd16 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+16) 8 := by
    simpa using g.requestRead (d := 16) (by decide)
  have fit16 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args rd16
  have v16 : u8.mem.readSize .q (u8.regs.rsi+16) = a.b.gate.spaceFlags.toBitVec := by
    rw [loc8,read_word _ _ fit16]
    exact cells8.space g e.fields (read_word _ _ fit16)
  have r8 := at_inst44 e f8 live8 p8
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r8
  change Path engine os.profile a.b [⟨u8.rip,4,[(.read,u8.regs.rsi+16,8)]⟩] u8 u9 at r8
  rw [p8,loc8] at r8
  have f9 : Framed a u9 := f8
  have live9 : u9.ms = none := live8
  have df9 : u9.flags.df = false := df8
  have amb9 : Quic.HeapFree.X86_64.ambient u9 = Quic.HeapFree.X86_64.ambient a.initial := amb8
  have p9 : u9.rip = a.b.entry + 48 := by
    change u8.rip + 4 = _
    rw [p8,BitVec.add_assoc]; rfl
  let u10 := inst48 u9
  have loc9 : u9.regs.rsp+112 = cell os.profile a.b 112 := by
    change u8.regs.rsp+112 = _
    rw [rsp8]; rfl
  have wr9 : writes os.profile a.b (cell os.profile a.b 112) 8 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide)))))
  have r9 := at_inst48 e f9 live9 p9
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r9
  change Path engine os.profile a.b [⟨u9.rip,5,[(.write,u9.regs.rsp+112,8)]⟩] u9 u10 at r9
  rw [p9,loc9] at r9
  obtain ⟨f10,mem9⟩ := store_at e f9 (t := u10) (w := a.b.gate.spaceFlags.toBitVec) wr9
    (by rw [← loc9,← v16];rfl)
  have bank10 := cells8.push (i := 112) (w := a.b.gate.spaceFlags.toBitVec) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem9
  have live10 : u10.ms = none := live9
  have df10 : u10.flags.df = false := df9
  have amb10 : Quic.HeapFree.X86_64.ambient u10 = Quic.HeapFree.X86_64.ambient a.initial := amb9
  have p10 : u10.rip = a.b.entry + 53 := by
    change u9.rip + 5 = _
    rw [p9,BitVec.add_assoc]; rfl
  let u11 := inst53 u10
  have loc10 : u10.regs.rsi+8 = a.b.request+8 := by
    change u8.regs.rsi+8 = _
    rw [rsi8]
  have rd8 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+8) 8 := by
    simpa using g.requestRead (d := 8) (by decide)
  have fit8 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args rd8
  have v8 : u10.mem.readSize .q (u10.regs.rsi+8) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc10,read_word _ _ fit8]
    exact bank10.conn g e.fields (read_word _ _ fit8)
  have r10 := at_inst53 e f10 live10 p10
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r10
  change Path engine os.profile a.b [⟨u10.rip,4,[(.read,u10.regs.rsi+8,8)]⟩] u10 u11 at r10
  rw [p10,loc10] at r10
  have f11 : Framed a u11 := f10
  have live11 : u11.ms = none := live10
  have df11 : u11.flags.df = false := df10
  have amb11 : Quic.HeapFree.X86_64.ambient u11 = Quic.HeapFree.X86_64.ambient a.initial := amb10
  have p11 : u11.rip = a.b.entry + 57 := by
    change u10.rip + 4 = _
    rw [p10,BitVec.add_assoc]; rfl
  let u12 := inst57 u11
  have r11 := at_inst57 e f11 live11 p11
  change Path engine os.profile a.b [⟨u11.rip,3,[]⟩] u11 u12 at r11
  rw [p11] at r11
  have f12 : Framed a u12 := f11
  have live12 : u12.ms = none := live11
  have df12 : u12.flags.df = false := df11
  have amb12 : Quic.HeapFree.X86_64.ambient u12 = Quic.HeapFree.X86_64.ambient a.initial := amb11
  have p12 : u12.rip = a.b.entry + 60 := by
    change u11.rip + 3 = _
    rw [p11,BitVec.add_assoc]; rfl
  have r1512 : u12.regs.r15 = a.b.arena := r158
  have r1412 : u12.regs.r14 = a.b.packet := r148
  have rsp12 : u12.regs.rsp = a.b.fp os.profile := rsp8
  have rsi12 : u12.regs.rsi = a.b.request := rsi8
  have r1212 : u12.regs.r12 = a.b.cursor := r128
  have r1312 : u12.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room := r138
  have rbx12 : u12.regs.rbx = a.b.connection := by
    change u10.mem.readSize .q (u10.regs.rsi+8) + u8.regs.r15 = _
    rw [v8,r158,BitVec.add_comm]; rfl
  have cells12 : Installed os.profile a.b (bytes a.initial.mem) (bytes u12.mem)
      ((112,a.b.gate.spaceFlags.toBitVec)::(104,a.b.cursor)::(96,a.b.report)::saved a.initial) := bank10
  clear_value u12
  let u13 := inst60 u12
  have loc12 : u12.regs.rsi = a.b.request := by
    change u12.regs.rsi = _
    rw [rsi12]
  have rd0 : Quic.HeapFree.Registered.inside a.b.args (a.b.request) 8 := by
    simpa using g.requestRead (d := 0) (by decide)
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args rd0
  have v0 : u12.mem.readSize .q (u12.regs.rsi) = BitVec.ofNat 64 a.b.streamOffset := by
    rw [loc12,read_word _ _ fit0]
    exact cells12.offset g e.fields (read_word _ _ fit0)
  have r12 := at_inst60 e f12 live12 p12
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r12
  change Path engine os.profile a.b [⟨u12.rip,3,[(.read,u12.regs.rsi,8)]⟩] u12 u13 at r12
  rw [p12,loc12] at r12
  have f13 : Framed a u13 := f12
  have live13 : u13.ms = none := live12
  have df13 : u13.flags.df = false := df12
  have amb13 : Quic.HeapFree.X86_64.ambient u13 = Quic.HeapFree.X86_64.ambient a.initial := amb12
  have p13 : u13.rip = a.b.entry + 63 := by
    change u12.rip + 3 = _
    rw [p12,BitVec.add_assoc]; rfl
  let u14 := inst63 u13
  have r13 := at_inst63 e f13 live13 p13
  change Path engine os.profile a.b [⟨u13.rip,3,[]⟩] u13 u14 at r13
  rw [p13] at r13
  have f14 : Framed a u14 := f13
  have live14 : u14.ms = none := live13
  have df14 : u14.flags.df = false := df13
  have amb14 : Quic.HeapFree.X86_64.ambient u14 = Quic.HeapFree.X86_64.ambient a.initial := amb13
  have p14 : u14.rip = a.b.entry + 66 := by
    change u13.rip + 3 = _
    rw [p13,BitVec.add_assoc]; rfl
  let u15 := inst66 u14
  have r14 := at_inst66 e f14 live14 p14
  change Path engine os.profile a.b [⟨u14.rip,3,[]⟩] u14 u15 at r14
  rw [p14] at r14
  have f15 : Framed a u15 := f14
  have live15 : u15.ms = none := live14
  have df15 : u15.flags.df = false := df14
  have amb15 : Quic.HeapFree.X86_64.ambient u15 = Quic.HeapFree.X86_64.ambient a.initial := amb14
  have p15 : u15.rip = a.b.entry + 69 := by
    change u14.rip + 3 = _
    rw [p14,BitVec.add_assoc]; rfl
  let u16 := inst69 u15
  have r15 := at_inst69 e f15 live15 p15
  change Path engine os.profile a.b [⟨u15.rip,3,[]⟩] u15 u16 at r15
  rw [p15] at r15
  have f16 : Framed a u16 := f15
  have live16 : u16.ms = none := live15
  have df16 : u16.flags.df = false := df15
  have amb16 : Quic.HeapFree.X86_64.ambient u16 = Quic.HeapFree.X86_64.ambient a.initial := amb15
  have p16 : u16.rip = a.b.entry + 72 := by
    change u15.rip + 3 = _
    rw [p15,BitVec.add_assoc]; rfl
  have r1516 : u16.regs.r15 = a.b.arena := r1512
  have r1416 : u16.regs.r14 = a.b.packet := r1412
  have rsp16 : u16.regs.rsp = a.b.fp os.profile := rsp12
  have r1216 : u16.regs.r12 = a.b.cursor := r1212
  have r1316 : u16.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room := r1312
  have rbx16 : u16.regs.rbx = a.b.connection := rbx12
  have rbp16 : u16.regs.rbp = a.b.stream := by
    change u12.mem.readSize .q u12.regs.rsi + u12.regs.r15 = _
    rw [v0,r1512,BitVec.add_comm];rfl
  have rax16 : u16.regs.rax = BitVec.ofNat 64 a.b.streamOffset := by
    change (u12.mem.readSize .q u12.regs.rsi + u12.regs.r15) - u12.regs.r15 = _
    rw [v0,BitVec.add_sub_cancel]
  have cells16 : Installed os.profile a.b (bytes a.initial.mem) (bytes u16.mem)
      ((112,a.b.gate.spaceFlags.toBitVec)::(104,a.b.cursor)::(96,a.b.report)::saved a.initial) := cells12
  clear_value u16
  let u17 := inst72 u16
  have loc16 : u16.regs.rsp+32 = cell os.profile a.b 32 := by
    change u16.regs.rsp+32 = _
    rw [rsp16]; rfl
  have diff := rax16
  have wr16 : writes os.profile a.b (cell os.profile a.b 32) 8 :=
    .inr (.inr (.inr (.inr (g.frameWord (off := 32) (by rw [fs];decide) (by decide)))))
  have r16 := at_inst72 e f16 live16 p16
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r16
  change Path engine os.profile a.b [⟨u16.rip,5,[(.write,u16.regs.rsp+32,8)]⟩] u16 u17 at r16
  rw [p16,loc16] at r16
  obtain ⟨f17,mem16⟩ := store_at e f16 (t := u17) (w := BitVec.ofNat 64 a.b.streamOffset) wr16
    (by rw [← loc16,← diff];rfl)
  have bank17 := cells16.push (i := 32) (w := BitVec.ofNat 64 a.b.streamOffset) g (by rw [fs];decide) (by decide)
    (by simp [initialSlots,saved]) mem16
  have live17 : u17.ms = none := live16
  have df17 : u17.flags.df = false := df16
  have amb17 : Quic.HeapFree.X86_64.ambient u17 = Quic.HeapFree.X86_64.ambient a.initial := amb16
  have p17 : u17.rip = a.b.entry + 77 := by
    change u16.rip + 5 = _
    rw [p16,BitVec.add_assoc]; rfl
  let u18 := inst77 u17
  have r17 := at_inst77 e f17 live17 p17
  change Path engine os.profile a.b [⟨u17.rip,7,[]⟩] u17 u18 at r17
  rw [p17] at r17
  have f18 : Framed a u18 := f17
  have live18 : u18.ms = none := live17
  have df18 : u18.flags.df = false := df17
  have amb18 : Quic.HeapFree.X86_64.ambient u18 = Quic.HeapFree.X86_64.ambient a.initial := amb17
  have p18 : u18.rip = a.b.entry + 84 := by
    change u17.rip + 7 = _
    rw [p17,BitVec.add_assoc]; rfl
  let u19 := inst84 u18
  have r18 := at_inst84 e f18 live18 p18
  change Path engine os.profile a.b [⟨u18.rip,5,[]⟩] u18 u19 at r18
  rw [p18] at r18
  have f19 : Framed a u19 := f18
  have live19 : u19.ms = none := live18
  have df19 : u19.flags.df = false := df18
  have amb19 : Quic.HeapFree.X86_64.ambient u19 = Quic.HeapFree.X86_64.ambient a.initial := amb18
  have p19 : u19.rip = a.b.entry + 89 := by
    change u18.rip + 5 = _
    rw [p18,BitVec.add_assoc]; rfl
  let u20 := inst89 u19
  have r19 := at_inst89 e f19 live19 p19
  change Path engine os.profile a.b [⟨u19.rip,5,[]⟩] u19 u20 at r19
  rw [p19] at r19
  have f20 : Framed a u20 := f19
  have live20 : u20.ms = none := live19
  have df20 : u20.flags.df = false := df19
  have amb20 : Quic.HeapFree.X86_64.ambient u20 = Quic.HeapFree.X86_64.ambient a.initial := amb19
  have p20 : u20.rip = a.b.entry + 94 := by
    change u19.rip + 5 = _
    rw [p19,BitVec.add_assoc]; rfl
  have tail : Path engine os.profile a.b (indexSetupLog os.profile a.b) u0 u20 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18.append (r19)))))))))))))))))))
  refine ⟨u20,?_,f20,p20,bank17,rsp16,r1516,r1416,rbp16,rbx16,r1216,r1316,?_,?_,?_,live20,df20,amb20⟩
  · unfold indexPrefix
    rw [List.map_append]
    exact .append beg (.block tail (indexSetupScope e))
  · exact congrArg (· + 928) r1516
  · have ofst : indexOffset os.profile = 32 := by cases os <;> rfl
    rw [indexInput,ofst]
    exact congrArg (· + 32) rsp16
  · have ofst : indexOffset os.profile = 32 := by cases os <;> rfl
    rw [indexOutput,ofst]
    exact congrArg (· + 40) rsp16

end Quic.StreamOut.X86_64
