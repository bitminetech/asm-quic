import Proofs.QuicAppFramesReadWord
import Proofs.QuicAppFramesX86InputSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def prepareLog0 (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+14,3,[]⟩,
   ⟨b.entry+17,3,[]⟩,
   ⟨b.entry+20,5,[(.write,cell p b 96,8)]⟩,
   ⟨b.entry+25,4,[(.read,b.request+24,8)]⟩,
   ⟨b.entry+29,3,[]⟩,
   ⟨b.entry+32,5,[(.write,cell p b 104,8)]⟩,
   ⟨b.entry+37,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+41,3,[]⟩,
   ⟨b.entry+44,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+48,5,[(.write,cell p b 112,8)]⟩,
   ⟨b.entry+53,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+56,3,[]⟩,
   ⟨b.entry+59,9,[(.write,cell p b 8,8)]⟩]

theorem prepareScope (e : Loaded l a) : Scoped os.profile a.b (prepareLog0 os.profile a.b) := by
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
      (x := (.read,a.b.request+24,8)) (show reads os.profile a.b (a.b.request+24) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 24) (w := 8) (by change 24 + 8 ≤ 32;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 29)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 104,8)) (show writes os.profile a.b (cell os.profile a.b 104) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 104) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 37)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 16) (w := 8) (by change 16 + 8 ≤ 32;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 41)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 8) (w := 8) (by change 8 + 8 ≤ 32;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 112,8)) (show writes os.profile a.b (cell os.profile a.b 112) 8 from
      .inr (.inr (.inr (.inr (g.frameWord (off := 112) (by rw [fs];decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 53)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from
      .inr (.inl (by simpa [Buffers.args] using Quic.HeapAlloc.Registered.inside_offset g.args (d := 0) (w := 8) (by change 0 + 8 ≤ 32;decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 59)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by rw [fs];decide)))) ?_
  exact .empty

def controlSlots (a : Invocation os) := (8,(8 : Address)) :: dataSlots a

def prepareLog (p : Profile) (b : Buffers) : List Event :=
  initLog p b ++ prepareLog0 p b

theorem prepare (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (prepareLog os.profile a.b).map Observation.step)
      a.initial t ∧ Active a t 68 0 ∧
        Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (controlSlots a) := by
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
  have loc3 : u3.regs.rsi+24 = a.b.request+24 := by
    change u0.regs.rsi+24 = _
    rw [request]
  have rd32 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+24) 8 := by
    simpa using g.requestRead (d := 24) (by decide)
  have fit32 : (a.b.request+24).toNat+8 ≤ 2^64 := subvalid g.args rd32
  have v32 : u3.mem.readSize .q (u3.regs.rsi+24) = BitVec.ofNat 64 a.b.q.skip := by
    rw [loc3,read_word _ _ fit32]
    exact bank3.skip g e.fields (read_word _ _ fit32)
  have r3 := at_inst25 e f3 live3 p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.read,u3.regs.rsi+24,8)]⟩] u3 u4 at r3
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
  have loc6 : u6.regs.rsi+16 = a.b.request+16 := by
    change u4.regs.rsi+16 = _
    rw [rsi4]
  have rd24 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+16) 8 := by
    simpa using g.requestRead (d := 16) (by decide)
  have fit24 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args rd24
  have v24 : u6.mem.readSize .q (u6.regs.rsi+16) = BitVec.ofNat 64 a.b.q.room := by
    rw [loc6,read_word _ _ fit24]
    exact bank6.room g e.fields (read_word _ _ fit24)
  have r6 := at_inst37 e f6 live6 p6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,4,[(.read,u6.regs.rsi+16,8)]⟩] u6 u7 at r6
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
    change u6.mem.readSize .q (u6.regs.rsi+16) + u5.regs.r12 = _
    rw [v24,cur,BitVec.add_comm]
  have cells8 : Installed os.profile a.b (bytes a.initial.mem) (bytes u8.mem)
      ((104,a.b.cursor)::(96,a.b.report)::saved a.initial) := bank6
  clear_value u8
  let u9 := inst44 u8
  have loc8 : u8.regs.rsi+8 = a.b.request+8 := by
    change u8.regs.rsi+8 = _
    rw [rsi8]
  have rd16 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+8) 8 := by
    simpa using g.requestRead (d := 8) (by decide)
  have fit16 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args rd16
  have v16 : u8.mem.readSize .q (u8.regs.rsi+8) = a.b.gate.spaceFlags.toBitVec := by
    rw [loc8,read_word _ _ fit16]
    exact cells8.space g e.fields (read_word _ _ fit16)
  have r8 := at_inst44 e f8 live8 p8
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r8
  change Path engine os.profile a.b [⟨u8.rip,4,[(.read,u8.regs.rsi+8,8)]⟩] u8 u9 at r8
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
  have loc10 : u10.regs.rsi = a.b.request := by
    change u8.regs.rsi = _
    rw [rsi8]
  have rd8 : Quic.HeapFree.Registered.inside a.b.args (a.b.request) 8 := by
    simpa using g.requestRead (d := 0) (by decide)
  have fit8 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args rd8
  have v8 : u10.mem.readSize .q (u10.regs.rsi) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc10,read_word _ _ fit8]
    exact bank10.conn g e.fields (read_word _ _ fit8)
  have r10 := at_inst53 e f10 live10 p10
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r10
  change Path engine os.profile a.b [⟨u10.rip,3,[(.read,u10.regs.rsi,8)]⟩] u10 u11 at r10
  rw [p10,loc10] at r10
  have f11 : Framed a u11 := f10
  have live11 : u11.ms = none := live10
  have df11 : u11.flags.df = false := df10
  have amb11 : Quic.HeapFree.X86_64.ambient u11 = Quic.HeapFree.X86_64.ambient a.initial := amb10
  have p11 : u11.rip = a.b.entry + 56 := by
    change u10.rip + 3 = _
    rw [p10,BitVec.add_assoc]; rfl
  let u12 := inst56 u11
  have r11 := at_inst56 e f11 live11 p11
  change Path engine os.profile a.b [⟨u11.rip,3,[]⟩] u11 u12 at r11
  rw [p11] at r11
  have f12 : Framed a u12 := f11
  have live12 : u12.ms = none := live11
  have df12 : u12.flags.df = false := df11
  have amb12 : Quic.HeapFree.X86_64.ambient u12 = Quic.HeapFree.X86_64.ambient a.initial := amb11
  have p12 : u12.rip = a.b.entry + 59 := by
    change u11.rip + 3 = _
    rw [p11,BitVec.add_assoc]; rfl
  have r1512 : u12.regs.r15 = a.b.arena := r158
  have r1412 : u12.regs.r14 = a.b.packet := r148
  have rsp12 : u12.regs.rsp = a.b.fp os.profile := rsp8
  have rsi12 : u12.regs.rsi = a.b.request := rsi8
  have r1212 : u12.regs.r12 = a.b.cursor := r128
  have r1312 : u12.regs.r13 = a.b.cursor + BitVec.ofNat 64 a.b.q.room := r138
  have rbx12 : u12.regs.rbx = a.b.connection := by
    change u10.mem.readSize .q (u10.regs.rsi) + u8.regs.r15 = _
    rw [v8,r158,BitVec.add_comm]; rfl
  have cells12 : Installed os.profile a.b (bytes a.initial.mem) (bytes u12.mem)
      ((112,a.b.gate.spaceFlags.toBitVec)::(104,a.b.cursor)::(96,a.b.report)::saved a.initial) := bank10
  let u13 := inst59 u12
  have loc12 : u12.regs.rsp+8 = cell os.profile a.b 8 := by rw [rsp12];rfl
  have r12 := at_inst59 e f12 live12 p12
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r12
  change Path engine os.profile a.b [⟨u12.rip,9,[(.write,u12.regs.rsp+8,8)]⟩] u12 u13 at r12
  rw [p12,loc12] at r12
  obtain ⟨f13,mem12⟩ := store_at (t := u13) (w := 8) e f12
    (g.cellWrite (i := 8) (by rw [fs];decide)) (by rw [← loc12];rfl)
  have bank13 := cells12.push (i := 8) (w := 8) g (by rw [fs];decide) (by decide)
    (by simp [saved]) mem12
  have tail : Path engine os.profile a.b (prepareLog0 os.profile a.b) u0 u13 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append
      (r7.append (r8.append (r9.append (r10.append (r11.append r12)))))))))))
  refine ⟨u13,?_,⟨f13,?_,rsp12,r1512,r1412,rbx12,?_,r1312,live12,df12,amb12⟩,bank13⟩
  · unfold prepareLog
    rw [List.map_append]
    exact .append beg (.block tail (prepareScope e))
  · change u12.rip+9 = _
    rw [p12,BitVec.add_assoc];rfl
  · simpa [Buffers.atByte] using r1212

end Quic.AppFrames.X86_64
