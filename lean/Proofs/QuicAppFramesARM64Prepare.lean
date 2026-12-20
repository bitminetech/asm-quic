import Proofs.QuicAppFramesReadWord
import Proofs.QuicAppFramesARM64InputSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def prepareLog0 (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[]⟩,
   ⟨b.entry+48,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+52,4,[]⟩,
   ⟨b.entry+56,4,[(.read,b.request+16,16)]⟩,
   ⟨b.entry+60,4,[]⟩,
   ⟨b.entry+64,4,[]⟩,
   ⟨b.entry+68,4,[]⟩,
   ⟨b.entry+72,4,[]⟩,
   ⟨b.entry+76,4,[(.write,cell p b 8,8)]⟩]

theorem prepareScope (e : Loaded l a) : Scoped os.profile a.b (prepareLog0 os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 32) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 44) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 48) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.request,8)) (show reads os.profile a.b a.b.request 8 from .inr (.inl (by simpa using g.requestRead (d := 0) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 52) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 56) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.request+16,16)) (show reads os.profile a.b (a.b.request+16) 16 from .inr (.inl (by simpa using Quic.HeapAlloc.Registered.inside_offset g.args (d := 16) (w := 16) (by change 16+16 ≤ 32; decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 60) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 64) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 68) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 72) (by rw [size os];decide) (by decide)
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 76) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  exact .empty

def controlSlots (a : Invocation os) := (8,(8 : Address)) :: dataSlots a

def prepareLog (p : Profile) (b : Buffers) := initLog p b ++ prepareLog0 p b

theorem prepare (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (prepareLog os.profile a.b).map Observation.step)
      a.initial t ∧ Active a t 80 0 ∧
        Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (controlSlots a) := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,packet,output,report,live,vec,x18⟩ := prologue e c
  have g := e.geometry
  let u1 := inst32 u0
  have r0 := at_inst32 e f0 live p0
  change Path engine os.profile a.b [⟨a.b.entry + 32,4,[]⟩] u0 u1 at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 36 := by
    change u0.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst36 u1
  have r1 := at_inst36 e f1 live p1
  change Path engine os.profile a.b [⟨a.b.entry + 36,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry + 40 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst40 u2
  have r2 := at_inst40 e f2 live p2
  change Path engine os.profile a.b [⟨a.b.entry + 40,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 44 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst44 u3
  have r3 := at_inst44 e f3 live p3
  change Path engine os.profile a.b [⟨a.b.entry + 44,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 48 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst48 u4
  have loc4 : reg u4 1 = a.b.request := by
    change reg u0 1 = _
    rw [request]
  have rd0 : Quic.HeapFree.Registered.inside a.b.args (a.b.request) 8 := by
    simpa using g.requestRead (d := 0) (by decide)
  have fit0 : (a.b.request).toNat+8 ≤ 2^64 := subvalid g.args rd0
  have v0 : u4.mem.read64 (reg u4 1) = BitVec.ofNat 64 a.b.connOffset := by
    rw [loc4,read_word _ _ fit0]
    exact bank.conn g e.fields (read_word _ _ fit0)
  have r4 := at_inst48 e f4 live p4
    (f4.read e _ _ (by rw [loc4];exact .inr (.inl rd0)))
  change Path engine os.profile a.b [⟨a.b.entry + 48,4,[(.read,reg u4 1,8)]⟩] u4 u5 at r4
  rw [loc4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 52 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  let u6 := inst52 u5
  have r5 := at_inst52 e f5 live p5
  change Path engine os.profile a.b [⟨a.b.entry + 52,4,[]⟩] u5 u6 at r5
  have f6 : Framed a u6 := f5
  have p6 : u6.pc = a.b.entry + 56 := by
    change u5.pc + 4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst56 u6
  have loc6 : reg u6 1+16 = a.b.request+16 := by
    change reg u0 1+16 = _
    rw [request]
  have rd16 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+16) 8 := by
    simpa using g.requestRead (d := 16) (by decide)
  have fit16 : (a.b.request+16).toNat+8 ≤ 2^64 := subvalid g.args rd16
  have v16 : u6.mem.read64 (reg u6 1+16) = BitVec.ofNat 64 a.b.q.room := by
    rw [loc6,read_word _ _ fit16]
    exact bank.room g e.fields (read_word _ _ fit16)
  have loc6b : reg u6 1+16+8 = a.b.request+24 := by rw [loc6,BitVec.add_assoc];rfl
  have rd24 : Quic.HeapFree.Registered.inside a.b.args (a.b.request+24) 8 := by
    simpa using g.requestRead (d := 24) (by decide)
  have fit24 : (a.b.request+24).toNat+8 ≤ 2^64 := subvalid g.args rd24
  have v24 : u6.mem.read64 (reg u6 1+16+8) = BitVec.ofNat 64 a.b.q.skip := by
    rw [loc6b,read_word _ _ fit24]
    exact bank.skip g e.fields (read_word _ _ fit24)
  have r6 := at_inst56 e f6 live p6
    (f6.read e _ _ (by rw [loc6];exact .inr (.inl rd16)))
    (f6.read e _ _ (by rw [loc6b];exact .inr (.inl rd24)))
  change Path engine os.profile a.b [⟨a.b.entry + 56,4,[(.read,reg u6 1+16,16)]⟩] u6 u7 at r6
  rw [loc6] at r6
  have f7 : Framed a u7 := f6
  have p7 : u7.pc = a.b.entry + 60 := by
    change u6.pc + 4 = _
    rw [p6,BitVec.add_assoc]; rfl
  let u8 := inst60 u7
  have r7 := at_inst60 e f7 live p7
  change Path engine os.profile a.b [⟨a.b.entry + 60,4,[]⟩] u7 u8 at r7
  have f8 : Framed a u8 := f7
  have p8 : u8.pc = a.b.entry + 64 := by
    change u7.pc + 4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst64 u8
  have r8 := at_inst64 e f8 live p8
  change Path engine os.profile a.b [⟨a.b.entry + 64,4,[]⟩] u8 u9 at r8
  have f9 : Framed a u9 := f8
  have p9 : u9.pc = a.b.entry + 68 := by
    change u8.pc + 4 = _
    rw [p8,BitVec.add_assoc];rfl
  let u10 := inst68 u9
  have r9 := at_inst68 e f9 live p9
  change Path engine os.profile a.b [⟨a.b.entry + 68,4,[]⟩] u9 u10 at r9
  have f10 : Framed a u10 := f9
  have p10 : u10.pc = a.b.entry + 72 := by
    change u9.pc + 4 = _
    rw [p9,BitVec.add_assoc];rfl
  let u11 := inst72 u10
  have r10 := at_inst72 e f10 live p10
  change Path engine os.profile a.b [⟨a.b.entry + 72,4,[]⟩] u10 u11 at r10
  have f11 : Framed a u11 := f10
  have p11 : u11.pc = a.b.entry + 76 := by
    change u10.pc + 4 = _
    rw [p10,BitVec.add_assoc];rfl
  let u12 := inst76 u11
  have loc11 : u11.sp+8 = cell os.profile a.b 8 := by change u0.sp+8 = _; rw [sp];rfl
  have al : u11.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change u0.sp.toNat % 16 = 0
    rw [sp]; exact g.fp_aligned
  have wr := g.cellWrite (i := 8) (by cases os <;> decide)
  have r11 := at_inst76 e f11 live p11 al (f11.write e _ _ (by rw [loc11];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+76,4,[(.write,u11.sp+8,8)]⟩] u11 u12 at r11
  rw [loc11] at r11
  obtain ⟨f12,mem⟩ := store_at (t := u12) (w := 8) e f11 wr (by rw [← loc11];rfl)
  have cells : Installed os.profile a.b (bytes a.initial.mem) (bytes u11.mem) (saved a.initial) := bank
  have bank12 := cells.push (i := 8) (w := 8) g (by cases os <;> decide) (by decide)
    (by simp [saved]) mem
  have tail : Path engine os.profile a.b (prepareLog0 os.profile a.b) u0 u12 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append
      (r7.append (r8.append (r9.append (r10.append r11))))))))))
  have cursor : reg u8 21 = a.b.cursor := by
    change reg u0 3 + u6.mem.read64 (reg u6 1+16+8) = _
    rw [output,v24];rfl
  refine ⟨u12,?_,⟨f12,?_,sp,arena,packet,?_,?_,?_,cursor,report,?_,live,vec,x18⟩,bank12⟩
  · unfold prepareLog
    rw [List.map_append]
    exact .append beg (.block tail (prepareScope e))
  · change u11.pc+4 = _
    rw [p11,BitVec.add_assoc];rfl
  · change reg u0 0 + u4.mem.read64 (reg u4 1) = _
    rw [arena,v0];rfl
  · change reg u8 21 = _
    simpa [Buffers.atByte] using cursor
  · change reg u8 21 + u6.mem.read64 (reg u6 1+16) = _
    rw [cursor,v16];rfl
  · change reg u0 1 + 8 = _
    rw [request]

end Quic.AppFrames.ARM64
