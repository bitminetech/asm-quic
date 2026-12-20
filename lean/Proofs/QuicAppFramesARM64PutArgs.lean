import Proofs.QuicAppFramesARM64PutSites
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64AfterPut

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {j : Field} {m : Bytes} {n : Nat}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def fieldBegin : Field → Nat
  | .retire => 360
  | .data => 516
  | .streams => 676

def argsLog (p : Profile) (b : Buffers) : Field → List Event
  | .retire =>
    [⟨b.entry+360,4,[(.read,b.connection+224,8)]⟩,
     ⟨b.entry+364,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+368,4,[]⟩,
     ⟨b.entry+372,4,[]⟩,
     ⟨b.entry+376,4,[]⟩]
  | .data =>
    [⟨b.entry+516,4,[(.read,b.connection+2128,8)]⟩,
     ⟨b.entry+520,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+524,4,[]⟩,
     ⟨b.entry+528,4,[]⟩,
     ⟨b.entry+532,4,[]⟩]
  | .streams =>
    [⟨b.entry+676,4,[(.read,b.connection+2168,8)]⟩,
     ⟨b.entry+680,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+684,4,[]⟩,
     ⟨b.entry+688,4,[]⟩,
     ⟨b.entry+692,4,[]⟩]

private theorem args_retire (e : Loaded l a) (h : Active a s 360 n)
    (pre : Prepared a m s .retire) (data : ControlData a.b m)
    (needed : Field.retire = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .retire) s t ∧
      BeforePut a m n .retire t ∧ Scoped os.profile a.b (argsLog os.profile a.b .retire) := by
  have g := e.geometry
  have bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a) := pre.1
  have rd : reads os.profile a.b (a.b.connection+224) 8 := .inl (Field.retire.range g)
  have valid : (a.b.connection+224).toNat + 8 ≤ 2^64 := subvalid g.state (Field.retire.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 19+224) = (Field.retire.number a.b.q).toBitVec := by
    rw [h.connection,read_word _ _ valid]
    exact bank.field g data .retire needed
  have p0 : s.pc = a.b.entry + 360 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst360 s
  have r0 := at_inst360 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.connection];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+360,4,[(.read,reg s 19+224,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 364 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst364 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst364 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+364,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.retire.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .retire) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 368 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst368 u2
  have r2 := at_inst368 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+368,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 372 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst372 u3
  have r3 := at_inst372 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+372,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 376 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst376 u4
  have r4 := at_inst376 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+376,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 380 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_,fun eq => pre.2 (congrArg Field.control eq)⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+224,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_data (e : Loaded l a) (h : Active a s 516 n)
    (pre : Prepared a m s .data) (data : ControlData a.b m)
    (needed : Field.data = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .data) s t ∧
      BeforePut a m n .data t ∧ Scoped os.profile a.b (argsLog os.profile a.b .data) := by
  have g := e.geometry
  have bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a) := pre.1
  have rd : reads os.profile a.b (a.b.connection+2128) 8 := .inl (Field.data.range g)
  have valid : (a.b.connection+2128).toNat + 8 ≤ 2^64 := subvalid g.state (Field.data.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 19+2128) = (Field.data.number a.b.q).toBitVec := by
    rw [h.connection,read_word _ _ valid]
    exact bank.field g data .data needed
  have p0 : s.pc = a.b.entry + 516 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst516 s
  have r0 := at_inst516 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.connection];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+516,4,[(.read,reg s 19+2128,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 520 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst520 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst520 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+520,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.data.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .data) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 524 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst524 u2
  have r2 := at_inst524 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+524,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 528 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst528 u3
  have r3 := at_inst528 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+528,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 532 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst532 u4
  have r4 := at_inst532 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+532,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 536 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_,fun eq => pre.2 (congrArg Field.control eq)⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 516)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2128,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 524)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 532)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_streams (e : Loaded l a) (h : Active a s 676 n)
    (pre : Prepared a m s .streams) (data : ControlData a.b m)
    (needed : Field.streams = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .streams) s t ∧
      BeforePut a m n .streams t ∧ Scoped os.profile a.b (argsLog os.profile a.b .streams) := by
  have g := e.geometry
  have bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a) := pre.1
  have rd : reads os.profile a.b (a.b.connection+2168) 8 := .inl (Field.streams.range g)
  have valid : (a.b.connection+2168).toNat + 8 ≤ 2^64 := subvalid g.state (Field.streams.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 19+2168) = (Field.streams.number a.b.q).toBitVec := by
    rw [h.connection,read_word _ _ valid]
    exact bank.field g data .streams needed
  have p0 : s.pc = a.b.entry + 676 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst676 s
  have r0 := at_inst676 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.connection];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+676,4,[(.read,reg s 19+2168,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 680 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst680 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst680 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+680,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.streams.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .streams) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 684 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst684 u2
  have r2 := at_inst684 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+684,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 688 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst688 u3
  have r3 := at_inst688 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+688,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 692 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst692 u4
  have r4 := at_inst692 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+692,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 696 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_,fun eq => pre.2 (congrArg Field.control eq)⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 676)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2168,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 680)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 684)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 688)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 692)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareField (e : Loaded l a) (j : Field) (h : Active a s (fieldBegin j) n)
    (bank : Prepared a m s j.control) (data : ControlData a.b m)
    (needed : j = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b j) s t ∧
      BeforePut a m n j t ∧ Scoped os.profile a.b (argsLog os.profile a.b j) := by
  cases j
  · exact args_retire e h bank data needed
  · exact args_data e h bank data needed
  · exact args_streams e h bank data needed

end Quic.AppFrames.ARM64
