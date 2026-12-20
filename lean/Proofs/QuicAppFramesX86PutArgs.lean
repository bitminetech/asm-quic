import Proofs.QuicAppFramesX86PutSites
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86AfterPut

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
  | .retire => 380
  | .data => 569
  | .streams => 754

def argsLog (p : Profile) (b : Buffers) : Field → List Event
  | .retire =>
    [⟨b.entry+380,7,[(.read,b.connection+224,8)]⟩,
     ⟨b.entry+387,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+391,3,[]⟩,
     ⟨b.entry+394,5,[]⟩,
     ⟨b.entry+399,5,[]⟩]
  | .data =>
    [⟨b.entry+569,7,[(.read,b.connection+2128,8)]⟩,
     ⟨b.entry+576,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+580,3,[]⟩,
     ⟨b.entry+583,5,[]⟩,
     ⟨b.entry+588,5,[]⟩]
  | .streams =>
    [⟨b.entry+754,7,[(.read,b.connection+2168,8)]⟩,
     ⟨b.entry+761,4,[(.write,Field.input p b,8)]⟩,
     ⟨b.entry+765,3,[]⟩,
     ⟨b.entry+768,5,[]⟩,
     ⟨b.entry+773,5,[]⟩]

private theorem args_retire (e : Loaded l a) (h : Active a s 380 n)
    (pre : Prepared a m s .retire) (data : ControlData a.b m)
    (needed : Field.retire = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .retire) s t ∧
      BeforePut a m n .retire t ∧ Scoped os.profile a.b (argsLog os.profile a.b .retire) := by
  have g := e.geometry
  have bank : Installed os.profile a.b m (bytes s.mem) (gateSlots a .retire) := pre
  have rd : reads os.profile a.b (a.b.connection+224) 8 := .inl (Field.retire.range g)
  have valid : (a.b.connection+224).toNat + 8 ≤ 2^64 := subvalid g.state (Field.retire.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbx+224) = (Field.retire.number a.b.q).toBitVec := by
    rw [h.connection,read_word _ _ valid]
    exact bank.field g data .retire needed
  have p0 : s.rip = a.b.entry + 380 := h.pc
  have f0 := h.frame
  let u1 := inst380 s
  have r0 := at_inst380 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+224,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 387 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst387 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst387 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.retire.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .retire) g (spaceForInput a .retire) mem
  have p2 : u2.rip = a.b.entry + 391 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst391 u2
  have r2 := at_inst391 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 394 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst394 u3
  have r3 := at_inst394 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 399 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst399 u4
  have r4 := at_inst399 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 404 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+224,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 387)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 391)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 399)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_data (e : Loaded l a) (h : Active a s 569 n)
    (pre : Prepared a m s .data) (data : ControlData a.b m)
    (needed : Field.data = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .data) s t ∧
      BeforePut a m n .data t ∧ Scoped os.profile a.b (argsLog os.profile a.b .data) := by
  have g := e.geometry
  have bank : Installed os.profile a.b m (bytes s.mem) (gateSlots a .data) := pre
  have rd : reads os.profile a.b (a.b.connection+2128) 8 := .inl (Field.data.range g)
  have valid : (a.b.connection+2128).toNat + 8 ≤ 2^64 := subvalid g.state (Field.data.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbx+2128) = (Field.data.number a.b.q).toBitVec := by
    rw [h.connection,read_word _ _ valid]
    exact bank.field g data .data needed
  have p0 : s.rip = a.b.entry + 569 := h.pc
  have f0 := h.frame
  let u1 := inst569 s
  have r0 := at_inst569 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+2128,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 576 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst576 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst576 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.data.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .data) g (spaceForInput a .data) mem
  have p2 : u2.rip = a.b.entry + 580 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst580 u2
  have r2 := at_inst580 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 583 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst583 u3
  have r3 := at_inst583 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 588 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst588 u4
  have r4 := at_inst588 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 593 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 569)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2128,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 580)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 583)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 588)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem args_streams (e : Loaded l a) (h : Active a s 754 n)
    (pre : Prepared a m s .streams) (data : ControlData a.b m)
    (needed : Field.streams = .retire → Quic.StreamFree.Registered.wordAt m (a.b.connection+224) = a.b.q.sequence.toBitVec) :
    ∃ t, Path engine os.profile a.b (argsLog os.profile a.b .streams) s t ∧
      BeforePut a m n .streams t ∧ Scoped os.profile a.b (argsLog os.profile a.b .streams) := by
  have g := e.geometry
  have bank : Installed os.profile a.b m (bytes s.mem) (gateSlots a .streams) := pre
  have rd : reads os.profile a.b (a.b.connection+2168) 8 := .inl (Field.streams.range g)
  have valid : (a.b.connection+2168).toNat + 8 ≤ 2^64 := subvalid g.state (Field.streams.range g)
  have wr : writes os.profile a.b (Field.input os.profile a.b) 8 :=
    g.cellWrite (i := bodyStart os.profile+0) (by cases os <;> decide)
  have value : s.mem.readSize .q (s.regs.rbx+2168) = (Field.streams.number a.b.q).toBitVec := by
    rw [h.connection,read_word _ _ valid]
    exact bank.field g data .streams needed
  have p0 : s.rip = a.b.entry + 754 := h.pc
  have f0 := h.frame
  let u1 := inst754 s
  have r0 := at_inst754 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+2168,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 761 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst761 u1
  have loc : u1.regs.rsp = Field.input os.profile a.b := by
    change s.regs.rsp = _
    rw [h.sp];cases os <;> simp [Field.input,localPtr,bodyStart,Quic.HeapAlloc.X86_64.OS.profile]
  have r1 := at_inst761 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.write,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨f2,mem⟩ := store_at e f1 (t := u2) (w := (Field.streams.number a.b.q).toBitVec) wr (by rw [← loc,← value];rfl)
  have pushed := bank.stageField (j := .streams) g (spaceForInput a .streams) mem
  have p2 : u2.rip = a.b.entry + 765 := by
    change u1.rip + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst765 u2
  have r2 := at_inst765 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 768 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst768 u3
  have r3 := at_inst768 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 773 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst773 u4
  have r4 := at_inst773 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 778 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,
    loc,?_,?_⟩,?_⟩
  · change s.regs.rsp + 8 = _
    rw [h.sp];cases os <;> rfl
  · change s.regs.rsp + 16 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 754)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2168,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 761)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.input os.profile a.b,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 765)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 768)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 773)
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

end Quic.AppFrames.X86_64
