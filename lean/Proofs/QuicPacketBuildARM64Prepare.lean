import Proofs.QuicPacketBuildARM64InputSites
import Proofs.QuicPacketBuildARM64Prologue

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def prepareLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+48,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+52,4,[]⟩,
   ⟨b.entry+56,4,[]⟩,
   ⟨b.entry+60,4,[(.write,cell p b 144,8)]⟩,
   ⟨b.entry+64,4,[]⟩,
   ⟨b.entry+68,4,[]⟩]

theorem prepareScope (e : Loaded l a) : Scoped os.profile a.b (prepareLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 144,8)) (g.cellWrite (i := 144) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepare (e : Loaded l a) (c : Children Arm64.State) (k : SpaceID)
    (key : k.value = BitVec.ofNat 64 a.b.space) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (prepareLog os.profile a.b) s t ∧
      Active a t 72 (BitVec.ofNat 64 a.b.start) ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (spaceSlots a k) ∧
      reg t 0 = spaceIn os.profile a.b ∧ reg t 1 = spaceOut os.profile a.b := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,output,packet,live,vec,plat⟩ := prologue e c
  have g := e.geometry
  have idx : spaceInOffset os.profile = 144 := by cases os <;> rfl
  have wr := g.cellWrite (i := 144) (by cases os <;> decide)
  let u1 := inst32 u0
  have r0 := at_inst32 (s := u0) e f0 live p0
  change Path engine os.profile a.b [⟨a.b.entry+32,4,[]⟩] u0 u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+36 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst36 u1
  have loc0 : reg u1 1 = a.b.request := by
    change reg u0 1 = _
    rw [request]
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 0) (by decide))
  have val0 : u1.mem.read64 (reg u1 1+0) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc0,show a.b.request + 0 = a.b.request by simp,read_word _ _ fit0]
    exact bank.conn g e.fields (read_word _ _ fit0)
  have r1 := at_inst36 (s := u1) e f1 live p1
    (f1.read e _ _ (by rw [loc0,show a.b.request + 0 = a.b.request by simp];exact .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))
  change Path engine os.profile a.b [⟨a.b.entry+36,4,[(.read,reg u1 1,8)]⟩] u1 u2 at r1
  rw [loc0] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry+40 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst40 u2
  have r2 := at_inst40 (s := u2) e f2 live p2
  change Path engine os.profile a.b [⟨a.b.entry+40,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry+44 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst44 u3
  have loc8 : reg u3 1+8 = a.b.request+8 := by
    change reg u0 1+8 = _
    rw [request]
  have fit8 : (a.b.request+8).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 8) (by decide))
  have val8 : u3.mem.read64 (reg u3 1+8) = BitVec.ofNat 64 a.b.space := by
    rw [loc8,read_word _ _ fit8]
    exact bank.space g e.fields (read_word _ _ fit8)
  have r3 := at_inst44 (s := u3) e f3 live p3
    (f3.read e _ _ (by rw [loc8];exact .inr (.inl (by simpa using g.requestRead (d := 8) (by decide)))))
  change Path engine os.profile a.b [⟨a.b.entry+44,4,[(.read,reg u3 1+8,8)]⟩] u3 u4 at r3
  rw [loc8] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry+48 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst48 u4
  have loc16 : reg u4 1+16 = a.b.request+16 := by
    change reg u0 1+16 = _
    rw [request]
  have fit16 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args (by simpa using g.requestRead (d := 16) (by decide))
  have val16 : u4.mem.read64 (reg u4 1+16) = BitVec.ofNat 64 a.b.start := by
    rw [loc16,read_word _ _ fit16]
    exact bank.startOffset g e.fields (read_word _ _ fit16)
  have r4 := at_inst48 (s := u4) e f4 live p4
    (f4.read e _ _ (by rw [loc16];exact .inr (.inl (by simpa using g.requestRead (d := 16) (by decide)))))
  change Path engine os.profile a.b [⟨a.b.entry+48,4,[(.read,reg u4 1+16,8)]⟩] u4 u5 at r4
  rw [loc16] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry+52 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst52 u5
  have r5 := at_inst52 (s := u5) e f5 live p5
  change Path engine os.profile a.b [⟨a.b.entry+52,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry+56 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst56 u6
  have r6 := at_inst56 (s := u6) e f6 live p6
  change Path engine os.profile a.b [⟨a.b.entry+56,4,[]⟩] u6 u7 at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry+60 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst60 u7
  have loc : u7.sp+144 = cell os.profile a.b 144 := by
    change u0.sp+144 = _
    rw [sp];rfl
  have arg : reg u7 20 = k.value := val8.trans key.symm
  have al : u7.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u0.sp.toNat % 16 = 0
    rw [sp];exact g.fp_aligned
  have r7 := at_inst60 (s := u7) e f7 live p7 al (f7.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+60,4,[(.write,u7.sp+144,8)]⟩] u7 u8 at r7
  rw [loc] at r7
  obtain ⟨f8,mem⟩ := store_at e f7 (t := u8) (w := k.value) wr (by rw [← loc,← arg];rfl)
  have pushed := bank.push (i := 144) (w := k.value) g
    (by cases os <;> decide) (by decide) (by simp [initialSlots,saved]) mem
  have p8 : u8.pc = a.b.entry+64 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst64 u8
  have r8 := at_inst64 (s := u8) e f8 live p8
  change Path engine os.profile a.b [⟨a.b.entry+64,4,[]⟩] u8 u9 at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.pc = a.b.entry+68 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst68 u9
  have r9 := at_inst68 (s := u9) e f9 live p9
  change Path engine os.profile a.b [⟨a.b.entry+68,4,[]⟩] u9 u10 at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.pc = a.b.entry+72 := by
    change u9.pc+4 = _
    rw [p9,BitVec.add_assoc];rfl
  have conn : reg u10 19 = a.b.connection := by
    change reg u0 0 + u1.mem.read64 (reg u1 1+0) = _
    rw [val0,arena];rfl
  refine ⟨u0,u10,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9))))))))),
    ⟨f10,p10,sp,arena,packet,conn,val16,output,val8,live,vec,plat⟩,?_,?_,?_⟩
  · rw [spaceSlots,idx];exact pushed
  · change u0.sp+144 = _
    rw [sp,spaceIn,idx];rfl
  · change u0.sp+152 = _
    rw [sp,spaceOut,idx];rfl

end Quic.PacketBuild.ARM64
