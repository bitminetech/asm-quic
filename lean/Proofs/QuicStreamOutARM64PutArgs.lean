import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutARM64GateImage
import Proofs.QuicStreamOutARM64AfterPut

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
  | .resetID => 184
  | .resetCode => 232
  | .resetFinal => 280
  | .stopID => 448
  | .stopCode => 496
  | .creditID => 672
  | .creditValue => 720

def argsLog (p : Profile) (b : Buffers) : Field → List Event
  | .resetID =>
    [⟨b.entry+184,4,[(.read,b.stream+32,8)]⟩,
     ⟨b.entry+188,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+192,4,[]⟩,
     ⟨b.entry+196,4,[]⟩,
     ⟨b.entry+200,4,[]⟩]
  | .resetCode =>
    [⟨b.entry+232,4,[(.read,b.stream+64,8)]⟩,
     ⟨b.entry+236,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+240,4,[]⟩,
     ⟨b.entry+244,4,[]⟩,
     ⟨b.entry+248,4,[]⟩]
  | .resetFinal =>
    [⟨b.entry+280,4,[(.read,b.stream+104,8)]⟩,
     ⟨b.entry+284,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+288,4,[]⟩,
     ⟨b.entry+292,4,[]⟩,
     ⟨b.entry+296,4,[]⟩]
  | .stopID =>
    [⟨b.entry+448,4,[(.read,b.stream+32,8)]⟩,
     ⟨b.entry+452,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+456,4,[]⟩,
     ⟨b.entry+460,4,[]⟩,
     ⟨b.entry+464,4,[]⟩]
  | .stopCode =>
    [⟨b.entry+496,4,[(.read,b.stream+64,8)]⟩,
     ⟨b.entry+500,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+504,4,[]⟩,
     ⟨b.entry+508,4,[]⟩,
     ⟨b.entry+512,4,[]⟩]
  | .creditID =>
    [⟨b.entry+672,4,[(.read,b.stream+32,8)]⟩,
     ⟨b.entry+676,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+680,4,[]⟩,
     ⟨b.entry+684,4,[]⟩,
     ⟨b.entry+688,4,[]⟩]
  | .creditValue =>
    [⟨b.entry+720,4,[(.read,b.stream+336,8)]⟩,
     ⟨b.entry+724,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+728,4,[]⟩,
     ⟨b.entry+732,4,[]⟩,
     ⟨b.entry+736,4,[]⟩]

private theorem args_resetID (e : Loaded l a) (h : Active a s 184 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .resetID) s t ∧
      BeforePut a m n .resetID t ∧ Scoped os.profile a.b (argsLog os.profile a.b .resetID) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+32) 8 := .inl (Field.resetID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetID.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 20+32) = (Field.resetID.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .resetID
  have p0 : s.pc = a.b.entry + 184 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst184 s
  have r0 := at_inst184 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.stream];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+184,4,[(.read,reg s 20+32,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 188 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst188 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst188 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+188,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.resetID.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .resetID) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 192 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst192 u2
  have r2 := at_inst192 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+192,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 196 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst196 u3
  have r3 := at_inst196 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+196,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 200 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst200 u4
  have r4 := at_inst200 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+200,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 204 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 184)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_resetCode (e : Loaded l a) (h : Active a s 232 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .resetCode) s t ∧
      BeforePut a m n .resetCode t ∧ Scoped os.profile a.b (argsLog os.profile a.b .resetCode) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+64) 8 := .inl (Field.resetCode.range g)
  have valid : (a.b.stream+64).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetCode.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 20+64) = (Field.resetCode.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .resetCode
  have p0 : s.pc = a.b.entry + 232 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst232 s
  have r0 := at_inst232 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.stream];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[(.read,reg s 20+64,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 236 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst236 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst236 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.resetCode.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .resetCode) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 240 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst240 u2
  have r2 := at_inst240 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+240,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 244 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst244 u3
  have r3 := at_inst244 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+244,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 248 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst248 u4
  have r4 := at_inst248 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+248,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 252 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+64,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_resetFinal (e : Loaded l a) (h : Active a s 280 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .resetFinal) s t ∧
      BeforePut a m n .resetFinal t ∧ Scoped os.profile a.b (argsLog os.profile a.b .resetFinal) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+104) 8 := .inl (Field.resetFinal.range g)
  have valid : (a.b.stream+104).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetFinal.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 20+104) = (Field.resetFinal.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .resetFinal
  have p0 : s.pc = a.b.entry + 280 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst280 s
  have r0 := at_inst280 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.stream];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+280,4,[(.read,reg s 20+104,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 284 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst284 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst284 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+284,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.resetFinal.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .resetFinal) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 288 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst288 u2
  have r2 := at_inst288 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+288,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 292 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst292 u3
  have r3 := at_inst292 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+292,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 296 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst296 u4
  have r4 := at_inst296 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+296,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 300 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 280)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+104,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 288)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_stopID (e : Loaded l a) (h : Active a s 448 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .stopID) s t ∧
      BeforePut a m n .stopID t ∧ Scoped os.profile a.b (argsLog os.profile a.b .stopID) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+32) 8 := .inl (Field.stopID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.stopID.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 20+32) = (Field.stopID.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .stopID
  have p0 : s.pc = a.b.entry + 448 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst448 s
  have r0 := at_inst448 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.stream];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+448,4,[(.read,reg s 20+32,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 452 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst452 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst452 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+452,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.stopID.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .stopID) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 456 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst456 u2
  have r2 := at_inst456 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+456,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 460 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst460 u3
  have r3 := at_inst460 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+460,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 464 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst464 u4
  have r4 := at_inst464 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+464,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 468 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_stopCode (e : Loaded l a) (h : Active a s 496 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .stopCode) s t ∧
      BeforePut a m n .stopCode t ∧ Scoped os.profile a.b (argsLog os.profile a.b .stopCode) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+64) 8 := .inl (Field.stopCode.range g)
  have valid : (a.b.stream+64).toNat + 8 ≤ 2^64 := subvalid g.state (Field.stopCode.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 20+64) = (Field.stopCode.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .stopCode
  have p0 : s.pc = a.b.entry + 496 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst496 s
  have r0 := at_inst496 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.stream];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+496,4,[(.read,reg s 20+64,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 500 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst500 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst500 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+500,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.stopCode.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .stopCode) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 504 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst504 u2
  have r2 := at_inst504 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+504,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 508 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst508 u3
  have r3 := at_inst508 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+508,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 512 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst512 u4
  have r4 := at_inst512 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+512,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 516 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+64,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_creditID (e : Loaded l a) (h : Active a s 672 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .creditID) s t ∧
      BeforePut a m n .creditID t ∧ Scoped os.profile a.b (argsLog os.profile a.b .creditID) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+32) 8 := .inl (Field.creditID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.creditID.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 20+32) = (Field.creditID.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .creditID
  have p0 : s.pc = a.b.entry + 672 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst672 s
  have r0 := at_inst672 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.stream];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+672,4,[(.read,reg s 20+32,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 676 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst676 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst676 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+676,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.creditID.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .creditID) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 680 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst680 u2
  have r2 := at_inst680 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+680,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 684 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst684 u3
  have r3 := at_inst684 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+684,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 688 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst688 u4
  have r4 := at_inst688 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+688,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 692 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 672)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 676)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 680)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 684)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 688)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_creditValue (e : Loaded l a) (h : Active a s 720 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .creditValue) s t ∧
      BeforePut a m n .creditValue t ∧ Scoped os.profile a.b (argsLog os.profile a.b .creditValue) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+336) 8 := .inl (Field.creditValue.range g)
  have valid : (a.b.stream+336).toNat + 8 ≤ 2^64 := subvalid g.state (Field.creditValue.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.read64 (reg s 20+336) = (Field.creditValue.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .creditValue
  have p0 : s.pc = a.b.entry + 720 := h.pc
  have f0 := h.frame
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  let u1 := inst720 s
  have r0 := at_inst720 (s := s) e f0 h.live p0 (f0.read e _ _ (by rw [h.stream];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+720,4,[(.read,reg s 20+336,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry + 724 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst724 u1
  have loc : u1.sp = Field.input os.profile a.b := by
    change s.sp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.ARM64.OS.profile]
  have r1 := at_inst724 (s := u1) e f1 h.live p1 al (f1.write e _ _ (by rw [loc];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+724,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.creditValue.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .creditValue) g (spaceForInput a) mem
  have p2 : u2.pc = a.b.entry + 728 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst728 u2
  have r2 := at_inst728 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+728,4,[]⟩] u2 u3 at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.pc = a.b.entry + 732 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst732 u3
  have r3 := at_inst732 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+732,4,[]⟩] u3 u4 at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.pc = a.b.entry + 736 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst736 u4
  have r4 := at_inst736 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨a.b.entry+736,4,[]⟩] u4 u5 at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.pc = a.b.entry + 740 := by
    change u4.pc + 4 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.sp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.sp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 720)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+336,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 724)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 728)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 732)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 736)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem prepareField (e : Loaded l a) (j : Field) (h : Active a s (fieldBegin j) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b j) s t ∧
      BeforePut a m n j t ∧ Scoped os.profile a.b (argsLog os.profile a.b j) := by
  cases j
  · exact args_resetID e h bank data
  · exact args_resetCode e h bank data
  · exact args_resetFinal e h bank data
  · exact args_stopID e h bank data
  · exact args_stopCode e h bank data
  · exact args_creditID e h bank data
  · exact args_creditValue e h bank data

end Quic.StreamOut.ARM64
