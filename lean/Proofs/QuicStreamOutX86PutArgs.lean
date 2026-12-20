import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86AfterPut

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {j : Field} {m : Bytes} {n : Nat}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def fieldBegin : Field → Nat
  | .resetID => 206
  | .resetCode => 256
  | .resetFinal => 306
  | .stopID => 492
  | .stopCode => 542
  | .creditID => 742
  | .creditValue => 792

def argsLog (p : Profile) (b : Buffers) : Field → List Event
  | .resetID =>
    [⟨b.entry+206,4,[(.read,b.stream+32,8)]⟩,
     ⟨b.entry+210,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+214,3,[]⟩,
     ⟨b.entry+217,5,[]⟩,
     ⟨b.entry+222,5,[]⟩]
  | .resetCode =>
    [⟨b.entry+256,4,[(.read,b.stream+64,8)]⟩,
     ⟨b.entry+260,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+264,3,[]⟩,
     ⟨b.entry+267,5,[]⟩,
     ⟨b.entry+272,5,[]⟩]
  | .resetFinal =>
    [⟨b.entry+306,4,[(.read,b.stream+104,8)]⟩,
     ⟨b.entry+310,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+314,3,[]⟩,
     ⟨b.entry+317,5,[]⟩,
     ⟨b.entry+322,5,[]⟩]
  | .stopID =>
    [⟨b.entry+492,4,[(.read,b.stream+32,8)]⟩,
     ⟨b.entry+496,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+500,3,[]⟩,
     ⟨b.entry+503,5,[]⟩,
     ⟨b.entry+508,5,[]⟩]
  | .stopCode =>
    [⟨b.entry+542,4,[(.read,b.stream+64,8)]⟩,
     ⟨b.entry+546,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+550,3,[]⟩,
     ⟨b.entry+553,5,[]⟩,
     ⟨b.entry+558,5,[]⟩]
  | .creditID =>
    [⟨b.entry+742,4,[(.read,b.stream+32,8)]⟩,
     ⟨b.entry+746,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+750,3,[]⟩,
     ⟨b.entry+753,5,[]⟩,
     ⟨b.entry+758,5,[]⟩]
  | .creditValue =>
    [⟨b.entry+792,7,[(.read,b.stream+336,8)]⟩,
     ⟨b.entry+799,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+803,3,[]⟩,
     ⟨b.entry+806,5,[]⟩,
     ⟨b.entry+811,5,[]⟩]

private theorem args_resetID (e : Loaded l a) (h : Active a s 206 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .resetID) s t ∧
      BeforePut a m n .resetID t ∧ Scoped os.profile a.b (argsLog os.profile a.b .resetID) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+32) 8 := .inl (Field.resetID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetID.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbp+32) = (Field.resetID.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .resetID
  have p0 : s.rip = a.b.entry + 206 := h.pc
  have f0 := h.frame
  let u1 := inst206 s
  have r0 := at_inst206 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+32,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 210 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst210 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst210 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.resetID.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .resetID) g (spaceForInput a) mem
  have p2 : u2.rip = a.b.entry + 214 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst214 u2
  have r2 := at_inst214 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 217 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst217 u3
  have r3 := at_inst217 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 222 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst222 u4
  have r4 := at_inst222 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 227 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 206)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 210)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 214)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 217)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_resetCode (e : Loaded l a) (h : Active a s 256 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .resetCode) s t ∧
      BeforePut a m n .resetCode t ∧ Scoped os.profile a.b (argsLog os.profile a.b .resetCode) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+64) 8 := .inl (Field.resetCode.range g)
  have valid : (a.b.stream+64).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetCode.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbp+64) = (Field.resetCode.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .resetCode
  have p0 : s.rip = a.b.entry + 256 := h.pc
  have f0 := h.frame
  let u1 := inst256 s
  have r0 := at_inst256 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+64,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 260 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst260 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst260 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.resetCode.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .resetCode) g (spaceForInput a) mem
  have p2 : u2.rip = a.b.entry + 264 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst264 u2
  have r2 := at_inst264 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 267 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst267 u3
  have r3 := at_inst267 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 272 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst272 u4
  have r4 := at_inst272 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 277 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+64,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 267)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_resetFinal (e : Loaded l a) (h : Active a s 306 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .resetFinal) s t ∧
      BeforePut a m n .resetFinal t ∧ Scoped os.profile a.b (argsLog os.profile a.b .resetFinal) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+104) 8 := .inl (Field.resetFinal.range g)
  have valid : (a.b.stream+104).toNat + 8 ≤ 2^64 := subvalid g.state (Field.resetFinal.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbp+104) = (Field.resetFinal.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .resetFinal
  have p0 : s.rip = a.b.entry + 306 := h.pc
  have f0 := h.frame
  let u1 := inst306 s
  have r0 := at_inst306 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+104,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 310 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst310 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst310 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.resetFinal.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .resetFinal) g (spaceForInput a) mem
  have p2 : u2.rip = a.b.entry + 314 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst314 u2
  have r2 := at_inst314 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 317 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst317 u3
  have r3 := at_inst317 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 322 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst322 u4
  have r4 := at_inst322 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 327 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 306)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+104,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 310)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 314)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 317)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 322)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_stopID (e : Loaded l a) (h : Active a s 492 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .stopID) s t ∧
      BeforePut a m n .stopID t ∧ Scoped os.profile a.b (argsLog os.profile a.b .stopID) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+32) 8 := .inl (Field.stopID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.stopID.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbp+32) = (Field.stopID.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .stopID
  have p0 : s.rip = a.b.entry + 492 := h.pc
  have f0 := h.frame
  let u1 := inst492 s
  have r0 := at_inst492 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+32,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 496 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst496 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst496 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.stopID.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .stopID) g (spaceForInput a) mem
  have p2 : u2.rip = a.b.entry + 500 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst500 u2
  have r2 := at_inst500 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 503 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst503 u3
  have r3 := at_inst503 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 508 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst508 u4
  have r4 := at_inst508 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 513 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 503)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 508)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_stopCode (e : Loaded l a) (h : Active a s 542 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .stopCode) s t ∧
      BeforePut a m n .stopCode t ∧ Scoped os.profile a.b (argsLog os.profile a.b .stopCode) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+64) 8 := .inl (Field.stopCode.range g)
  have valid : (a.b.stream+64).toNat + 8 ≤ 2^64 := subvalid g.state (Field.stopCode.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbp+64) = (Field.stopCode.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .stopCode
  have p0 : s.rip = a.b.entry + 542 := h.pc
  have f0 := h.frame
  let u1 := inst542 s
  have r0 := at_inst542 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+64,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 546 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst546 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst546 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.stopCode.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .stopCode) g (spaceForInput a) mem
  have p2 : u2.rip = a.b.entry + 550 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst550 u2
  have r2 := at_inst550 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 553 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst553 u3
  have r3 := at_inst553 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 558 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst558 u4
  have r4 := at_inst558 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 563 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 542)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+64,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 546)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 550)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 553)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 558)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_creditID (e : Loaded l a) (h : Active a s 742 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .creditID) s t ∧
      BeforePut a m n .creditID t ∧ Scoped os.profile a.b (argsLog os.profile a.b .creditID) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+32) 8 := .inl (Field.creditID.range g)
  have valid : (a.b.stream+32).toNat + 8 ≤ 2^64 := subvalid g.state (Field.creditID.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbp+32) = (Field.creditID.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .creditID
  have p0 : s.rip = a.b.entry + 742 := h.pc
  have f0 := h.frame
  let u1 := inst742 s
  have r0 := at_inst742 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+32,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 746 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst746 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst746 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.creditID.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .creditID) g (spaceForInput a) mem
  have p2 : u2.rip = a.b.entry + 750 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst750 u2
  have r2 := at_inst750 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 753 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst753 u3
  have r3 := at_inst753 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 758 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst758 u4
  have r4 := at_inst758 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 763 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 742)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+32,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 746)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 750)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 753)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 758)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_creditValue (e : Loaded l a) (h : Active a s 792 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) (data : ControlData a.b m) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .creditValue) s t ∧
      BeforePut a m n .creditValue t ∧ Scoped os.profile a.b (argsLog os.profile a.b .creditValue) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+336) 8 := .inl (Field.creditValue.range g)
  have valid : (a.b.stream+336).toNat + 8 ≤ 2^64 := subvalid g.state (Field.creditValue.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbp+336) = (Field.creditValue.number a.b.q).toBitVec := by
    rw [h.stream,read_word _ _ valid]
    exact bank.field g data .creditValue
  have p0 : s.rip = a.b.entry + 792 := h.pc
  have f0 := h.frame
  let u1 := inst792 s
  have r0 := at_inst792 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbp+336,8)]⟩] s u1 at r0
  rw [p0,h.stream] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 799 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst799 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst799 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.creditValue.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .creditValue) g (spaceForInput a) mem
  have p2 : u2.rip = a.b.entry + 803 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst803 u2
  have r2 := at_inst803 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 806 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst806 u3
  have r3 := at_inst806 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 811 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst811 u4
  have r4 := at_inst811 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 816 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 792)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+336,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 799)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 803)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 806)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 811)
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

end Quic.StreamOut.X86_64
