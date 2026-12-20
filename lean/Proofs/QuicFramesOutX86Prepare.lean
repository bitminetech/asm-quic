import Proofs.QuicFramesOutX86Active

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def prepareLog0 (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+17,3,[]⟩,
   ⟨b.entry+20,3,[(.read,b.request,8)]⟩,
   ⟨b.entry+23,3,[]⟩,
   ⟨b.entry+26,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+30,3,[]⟩,
   ⟨b.entry+33,4,[(.write,cell p b 0,8)]⟩,
   ⟨b.entry+37,4,[(.read,b.packet+32,8)]⟩,
   ⟨b.entry+41,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+45,3,[]⟩,
   ⟨b.entry+48,7,[]⟩,
   ⟨b.entry+55,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+60,5,[(.write,cell p b 16,8)]⟩]

theorem prepareScope (e : Loaded l a) : Scoped os.profile a.b (prepareLog0 os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 17) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 20) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 23) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 26) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 30) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 33) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 0,8)) (g.cellWrite (i := 0) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 37) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.packet+32,8)) (show reads os.profile a.b (a.b.packet+32) 8 from .inr (.inr (.inl g.packetID))))) ?_
  refine Scoped.cons (g.observed (d := 41) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 45) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 48) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 55) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 60) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 16,8)) (g.cellWrite (i := 16) (by cases os <;> decide)))) ?_
  exact .empty

def prepareLog (p : Profile) (b : Buffers) := initLog p b ++ prepareLog0 p b

private theorem addresses (e : Loaded l a) (c : Children Cpu) :
    ∃ t u, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial t ∧
      Path engine os.profile a.b
        [⟨a.b.entry+17,3,[]⟩,
         ⟨a.b.entry+20,3,[(.read,a.b.request,8)]⟩,
         ⟨a.b.entry+23,3,[]⟩,
         ⟨a.b.entry+26,4,[(.read,a.b.request+8,8)]⟩,
         ⟨a.b.entry+30,3,[]⟩] t u ∧
      Framed a u ∧ Installed os.profile a.b (bytes a.initial.mem) (bytes u.mem) (initialSlots a.initial) ∧
      u.regs.rsp = a.b.fp os.profile ∧ u.rip = a.b.entry + 33 ∧
      u.regs.r15 = a.b.arena ∧ u.regs.rsi = a.b.request ∧ u.regs.rdx = a.b.packet ∧
      u.regs.rcx = a.b.output ∧ u.regs.r8 = a.b.report ∧ u.ms = none ∧
      u.regs.r14 = a.b.sprec ∧ u.regs.rbx = a.b.connection ∧
      Quic.HeapFree.X86_64.ambient u = Quic.HeapFree.X86_64.ambient a.initial := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,packet,output,report,live,df,amb⟩ := prologue e c
  have g := e.geometry
  have live0 := live
  let u1 := inst17 u0
  have r0 := at_inst17 e f0 live0 p0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have f1 : Framed a u1 := f0
  have live1 : u1.ms = none := live0
  have p1 : u1.rip = a.b.entry + 20 := by
    change u0.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst20 u1
  have loc0 : u1.regs.rsi = a.b.request := by
    change u0.regs.rsi = _
    rw [request]
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have val0 : u1.mem.readSize .q (u1.regs.rsi) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc0,read_word _ _ fit0]
    exact bank.conn g e.fields (read_word _ _ fit0)
  have r1 := at_inst20 e f1 live1 p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,3,[(.read,u1.regs.rsi,8)]⟩] u1 u2 at r1
  rw [p1,loc0] at r1
  have f2 : Framed a u2 := f1
  have live2 : u2.ms = none := live1
  have p2 : u2.rip = a.b.entry + 23 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst23 u2
  have r2 := at_inst23 e f2 live2 p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have live3 : u3.ms = none := live2
  have p3 : u3.rip = a.b.entry + 26 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst26 u3
  have loc8 : u3.regs.rsi+8 = a.b.request+8 := by
    change u0.regs.rsi+8 = _
    rw [request]
  have fit8 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have val8 : u3.mem.readSize .q (u3.regs.rsi+8) = BitVec.ofNat 64 a.b.spaceOffset := by
    rw [loc8,read_word _ _ fit8]
    exact bank.space g e.fields (read_word _ _ fit8)
  have r3 := at_inst26 e f3 live3 p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.read,u3.regs.rsi+8,8)]⟩] u3 u4 at r3
  rw [p3,loc8] at r3
  have f4 : Framed a u4 := f3
  have live4 : u4.ms = none := live3
  have p4 : u4.rip = a.b.entry + 30 := by
    change u3.rip + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst30 u4
  have r4 := at_inst30 e f4 live4 p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have live5 : u5.ms = none := live4
  have p5 : u5.rip = a.b.entry + 33 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u0,u5,beg,r0.append (r1.append (r2.append (r3.append r4))),
    f5,bank,sp,p5,arena,request,packet,output,report,live5,?_,?_,?_⟩
  · change u3.mem.readSize .q (u3.regs.rsi+8) + u0.regs.rdi = _
    rw [val8,arena,BitVec.add_comm,spaceAddress]
  · change u1.mem.readSize .q u1.regs.rsi + u0.regs.rdi = _
    rw [val0,arena,BitVec.add_comm];rfl
  · simp only [u5,u4,u3,u2,u1,Quic.HeapFree.X86_64.ambient,inst17,inst20,inst23,inst26,inst30,
      Flags.add,Flags.fromResult] at amb ⊢
    exact amb

theorem prepare (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (prepareLog os.profile a.b).map Observation.step)
      a.initial t ∧ Active a t 65 0 ∧
        Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (dataSlots a) := by
  obtain ⟨u0,u5,beg,earlier,f5,bank,sp,p5,arena,request,packet,output,report,live5,
    sprec,conn,amb⟩ := addresses e c
  have g := e.geometry
  have fs : frame os.profile = 216 := by cases os <;> rfl
  let u6 := inst33 u5
  have locW5 : u5.regs.rsp = cell os.profile a.b 0 := by
    change u5.regs.rsp = _
    rw [sp]; simp [cell]
  have wr5 : writes os.profile a.b (cell os.profile a.b 0) 8 := g.cellWrite (i := 0) (by rw [fs];decide)
  have r5 := at_inst33 e f5 live5 p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,4,[(.write,u5.regs.rsp,8)]⟩] u5 u6 at r5
  rw [p5,locW5] at r5
  obtain ⟨f6,mem5⟩ := store_at e f5 (t := u6) (w := a.b.packet) wr5
    (by rw [← locW5,← packet]; rfl)
  have bank6 := bank.push (i := 0) (w := a.b.packet) g (by rw [fs];decide) (by decide) (by simp [initialSlots,saved]) mem5
  have live6 : u6.ms = none := live5
  have p6 : u6.rip = a.b.entry + 37 := by
    change u5.rip + 4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst37 u6
  have loc32 : u6.regs.rdx+32 = a.b.packet+32 := by
    change u5.regs.rdx+32 = _
    rw [packet]
  have fit32 : (a.b.packet+32).toNat+8 ≤ 2^64 := subvalid g.record g.packetID
  have val32 : u6.mem.readSize .q (u6.regs.rdx+32) = BitVec.ofNat 64 a.b.space := by
    rw [loc32,read_word _ _ fit32]
    exact bank6.packetID g e.fields (read_word _ _ fit32)
  have r6 := at_inst37 e f6 live6 p6
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r6
  change Path engine os.profile a.b [⟨u6.rip,4,[(.read,u6.regs.rdx+32,8)]⟩] u6 u7 at r6
  rw [p6,loc32] at r6
  have f7 : Framed a u7 := f6
  have live7 : u7.ms = none := live6
  have p7 : u7.rip = a.b.entry + 41 := by
    change u6.rip + 4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst41 u7
  have loc16 : u7.regs.rsi+16 = a.b.request+16 := by
    change u5.regs.rsi+16 = _
    rw [request]
  have fit16 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have val16 : u7.mem.readSize .q (u7.regs.rsi+16) = BitVec.ofNat 64 a.b.start := by
    rw [loc16,read_word _ _ fit16]
    exact bank6.startOffset g e.fields (read_word _ _ fit16)
  have r7 := at_inst41 e f7 live7 p7
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r7
  change Path engine os.profile a.b [⟨u7.rip,4,[(.read,u7.regs.rsi+16,8)]⟩] u7 u8 at r7
  rw [p7,loc16] at r7
  have f8 : Framed a u8 := f7
  have live8 : u8.ms = none := live7
  have p8 : u8.rip = a.b.entry + 45 := by
    change u7.rip + 4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst45 u8
  have r8 := at_inst45 e f8 live8 p8
  change Path engine os.profile a.b [⟨u8.rip,3,[]⟩] u8 u9 at r8
  rw [p8] at r8
  have f9 : Framed a u9 := f8
  have live9 : u9.ms = none := live8
  have p9 : u9.rip = a.b.entry + 48 := by
    change u8.rip + 3 = _
    rw [p8,BitVec.add_assoc];rfl
  have cursor : u9.regs.r12 = a.b.cursor := by
    change u7.mem.readSize .q (u7.regs.rsi+16) + u5.regs.rcx = _
    rw [val16,output,BitVec.add_comm];rfl
  let u10 := inst48 u9
  have r9 := at_inst48 e f9 live9 p9
  change Path engine os.profile a.b [⟨u9.rip,7,[]⟩] u9 u10 at r9
  rw [p9] at r9
  have f10 : Framed a u10 := f9
  have live10 : u10.ms = none := live9
  have p10 : u10.rip = a.b.entry + 55 := by
    change u9.rip + 7 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst55 u10
  have locW10 : u10.regs.rsp+8 = cell os.profile a.b 8 := by
    change u5.regs.rsp+8 = _
    rw [sp]; simp [cell]
  have wr10 : writes os.profile a.b (cell os.profile a.b 8) 8 := g.cellWrite (i := 8) (by rw [fs];decide)
  have r10 := at_inst55 e f10 live10 p10
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r10
  change Path engine os.profile a.b [⟨u10.rip,5,[(.write,u10.regs.rsp+8,8)]⟩] u10 u11 at r10
  rw [p10,locW10] at r10
  obtain ⟨f11,mem10⟩ := store_at e f10 (t := u11) (w := a.b.cursor) wr10
    (by rw [← locW10,← cursor]; rfl)
  have bank11 := bank6.push (i := 8) (w := a.b.cursor) g (by rw [fs];decide) (by decide) (by simp [initialSlots,saved]) mem10
  have live11 : u11.ms = none := live10
  have p11 : u11.rip = a.b.entry + 60 := by
    change u10.rip + 5 = _
    rw [p10,BitVec.add_assoc];rfl
  let u12 := inst60 u11
  have locW11 : u11.regs.rsp+16 = cell os.profile a.b 16 := by
    change u5.regs.rsp+16 = _
    rw [sp]; simp [cell]
  have wr11 : writes os.profile a.b (cell os.profile a.b 16) 8 := g.cellWrite (i := 16) (by rw [fs];decide)
  have r11 := at_inst60 e f11 live11 p11
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r11
  change Path engine os.profile a.b [⟨u11.rip,5,[(.write,u11.regs.rsp+16,8)]⟩] u11 u12 at r11
  rw [p11,locW11] at r11
  obtain ⟨f12,mem11⟩ := store_at e f11 (t := u12) (w := a.b.report) wr11
    (by rw [← locW11,← report]; rfl)
  have bank12 := bank11.push (i := 16) (w := a.b.report) g (by rw [fs];decide) (by decide) (by simp [initialSlots,saved]) mem11
  have live12 : u12.ms = none := live11
  have p12 : u12.rip = a.b.entry + 65 := by
    change u11.rip + 5 = _
    rw [p11,BitVec.add_assoc];rfl
  have tail : Path engine os.profile a.b (prepareLog0 os.profile a.b) u0 u12 :=
    earlier.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append r11))))))
  have amb12 : Quic.HeapFree.X86_64.ambient u12 = Quic.HeapFree.X86_64.ambient a.initial := by
    simp only [u12,u11,u10,u9,u8,u7,u6,Quic.HeapFree.X86_64.ambient,inst33,inst37,inst41,inst45,
      inst48,inst55,inst60,Flags.add,Flags.fromResult] at amb ⊢
    exact amb
  have df12 : u12.flags.df = false := (congrArg Prod.fst amb12).trans e.direction
  refine ⟨u12,?_,⟨f12,p12,sp,arena,sprec,val32,conn,?_,?_,live12,df12,amb12⟩,bank12⟩
  · unfold prepareLog
    rw [List.map_append]
    exact .append beg (.block tail (prepareScope e))
  · change u9.regs.r12 = _
    simpa [Buffers.atByte] using cursor
  · change u5.regs.rcx + 1184 = _
    rw [output];rfl

end Quic.FramesOut.X86_64
