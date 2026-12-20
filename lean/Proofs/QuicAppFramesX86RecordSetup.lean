import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesX86RecordCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86RecordSites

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

variable {m : Bytes} {n : Nat}

def refStart : Recorded → Nat
  | .done => 142
  | .retire => 444
  | .data => 630
  | .streams => 815

def refSetupLog (p : Profile) (b : Buffers) : Recorded → List Event
  | .done =>
    [⟨b.entry+142,9,[(.write,cell p b 32,8)]⟩,
     ⟨b.entry+151,9,[(.write,cell p b 40,8)]⟩,
     ⟨b.entry+160,3,[]⟩,
     ⟨b.entry+163,5,[]⟩]
  | .retire =>
    [⟨b.entry+444,5,[(.read,cell p b 64,8)]⟩,
     ⟨b.entry+449,9,[(.write,cell p b 32,8)]⟩,
     ⟨b.entry+458,5,[(.write,cell p b 40,8)]⟩,
     ⟨b.entry+463,3,[]⟩,
     ⟨b.entry+466,5,[]⟩]
  | .data =>
    [⟨b.entry+630,9,[(.write,cell p b 32,8)]⟩,
     ⟨b.entry+639,9,[(.write,cell p b 40,8)]⟩,
     ⟨b.entry+648,3,[]⟩,
     ⟨b.entry+651,5,[]⟩]
  | .streams =>
    [⟨b.entry+815,9,[(.write,cell p b 32,8)]⟩,
     ⟨b.entry+824,9,[(.write,cell p b 40,8)]⟩,
     ⟨b.entry+833,3,[]⟩,
     ⟨b.entry+836,5,[]⟩]

private theorem setup_done (e : Loaded l a) (h : Active a s 142 n)
    (pre : Prepared a m s .done) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .done) s t ∧
      BeforeRecord a m n .done t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .done) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 142 := h.pc
  have f0 := h.frame
  have bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a) := pre
  let u1 := inst142 s
  have r0 := at_inst142 (s := s) e f0 h.live p0
  have loc32 : s.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+32,8)]⟩] s u1 at r0
  rw [p0,loc32] at r0
  obtain ⟨f1,mem1⟩ := store_at e f0 (t := u1) (w := 6) wr
    (by rw [← loc32];rfl)
  have first := bank.push (i := 32) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem1
  have p1 : u1.rip = a.b.entry + 151 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst151 u1
  have r1 := at_inst151 (s := u1) e f1 h.live p1
  have loc40 : u1.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,u1.regs.rsp+40,8)]⟩] u1 u2 at r1
  rw [p1,loc40] at r1
  obtain ⟨f2,mem2⟩ := store_at e f1 (t := u2) (w := 0) hi
    (by rw [← loc40];rfl)
  have pushed := first.push (i := 40) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.rip = a.b.entry + 160 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst160 u2
  have r2 := at_inst160 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 163 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst163 u3
  have r3 := at_inst163 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 168 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,h.packet,
      loc32.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 142)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 32,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 151)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 40,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 163)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_retire (e : Loaded l a) (h : Active a s 444 n)
    (pre : Prepared a m s .retire) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .retire) s t ∧
      BeforeRecord a m n .retire t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .retire) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 444 := h.pc
  have f0 := h.frame
  have bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a) := Installed.drop pre
  have savedSeq : Installed os.profile a.b m (bytes s.mem) ((64,a.b.q.sequence.toBitVec)::controlSlots a) := pre
  have existsSeq : (64,a.b.q.sequence.toBitVec) ∈ ((64,a.b.q.sequence.toBitVec)::controlSlots a) := .head _
  have rd := savedSeq.cellRead g existsSeq
  have value : s.mem.readSize .q (s.regs.rsp+64) = a.b.q.sequence.toBitVec := by
    rw [show s.regs.rsp+64 = cell os.profile a.b 64 by rw [h.sp];rfl]
    exact (Quic.TPWrite.X86_64.read_word _ _ (savedSeq.cellValid g existsSeq)).trans (savedSeq.value _ _ existsSeq)
  let u1 := inst444 s
  have r0 := at_inst444 (s := s) e f0 h.live p0
  have loc64 : s.regs.rsp+64 = cell os.profile a.b 64 := by
    change s.regs.rsp+64 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+64,8)]⟩] s u1 at r0
  rw [p0,loc64] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry + 449 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst449 u1
  have r1 := at_inst449 (s := u1) e f1 h.live p1
  have loc32 : u1.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,u1.regs.rsp+32,8)]⟩] u1 u2 at r1
  rw [p1,loc32] at r1
  obtain ⟨f2,mem2⟩ := store_at e f1 (t := u2) (w := 9) wr
    (by rw [← loc32];rfl)
  have first := bank.push (i := 32) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.rip = a.b.entry + 458 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst458 u2
  have r2 := at_inst458 (s := u2) e f2 h.live p2
  have loc40 : u2.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,u2.regs.rsp+40,8)]⟩] u2 u3 at r2
  rw [p2,loc40] at r2
  obtain ⟨f3,mem3⟩ := store_at e f2 (t := u3) (w := a.b.q.sequence.toBitVec) hi
    (by rw [← loc40,← value];rfl)
  have pushed := first.push (i := 40) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem3
  have p3 : u3.rip = a.b.entry + 463 := by
    change u2.rip + 5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst463 u3
  have r3 := at_inst463 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 466 := by
    change u3.rip + 3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst466 u4
  have r4 := at_inst466 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 471 := by
    change u4.rip + 5 = _
    rw [p4,BitVec.add_assoc];rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),
    ⟨⟨f5,p5,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,h.packet,
      loc32.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 64,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 449)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 32,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 458)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 40,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 463)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 466)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_data (e : Loaded l a) (h : Active a s 630 n)
    (pre : Prepared a m s .data) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .data) s t ∧
      BeforeRecord a m n .data t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .data) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 630 := h.pc
  have f0 := h.frame
  have bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a) := pre
  let u1 := inst630 s
  have r0 := at_inst630 (s := s) e f0 h.live p0
  have loc32 : s.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+32,8)]⟩] s u1 at r0
  rw [p0,loc32] at r0
  obtain ⟨f1,mem1⟩ := store_at e f0 (t := u1) (w := 3) wr
    (by rw [← loc32];rfl)
  have first := bank.push (i := 32) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem1
  have p1 : u1.rip = a.b.entry + 639 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst639 u1
  have r1 := at_inst639 (s := u1) e f1 h.live p1
  have loc40 : u1.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,u1.regs.rsp+40,8)]⟩] u1 u2 at r1
  rw [p1,loc40] at r1
  obtain ⟨f2,mem2⟩ := store_at e f1 (t := u2) (w := 0) hi
    (by rw [← loc40];rfl)
  have pushed := first.push (i := 40) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.rip = a.b.entry + 648 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst648 u2
  have r2 := at_inst648 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 651 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst651 u3
  have r3 := at_inst651 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 656 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,h.packet,
      loc32.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 630)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 32,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 639)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 40,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 651)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_streams (e : Loaded l a) (h : Active a s 815 n)
    (pre : Prepared a m s .streams) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .streams) s t ∧
      BeforeRecord a m n .streams t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .streams) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 32) (by cases os <;> decide)
  have hi := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 815 := h.pc
  have f0 := h.frame
  have bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a) := pre
  let u1 := inst815 s
  have r0 := at_inst815 (s := s) e f0 h.live p0
  have loc32 : s.regs.rsp+32 = cell os.profile a.b 32 := by
    change s.regs.rsp+32 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+32,8)]⟩] s u1 at r0
  rw [p0,loc32] at r0
  obtain ⟨f1,mem1⟩ := store_at e f0 (t := u1) (w := 5) wr
    (by rw [← loc32];rfl)
  have first := bank.push (i := 32) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem1
  have p1 : u1.rip = a.b.entry + 824 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst824 u1
  have r1 := at_inst824 (s := u1) e f1 h.live p1
  have loc40 : u1.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp];rfl
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,9,[(.write,u1.regs.rsp+40,8)]⟩] u1 u2 at r1
  rw [p1,loc40] at r1
  obtain ⟨f2,mem2⟩ := store_at e f1 (t := u2) (w := 0) hi
    (by rw [← loc40];rfl)
  have pushed := first.push (i := 40) g (by cases os <;> decide) (by decide)
    (by simp [controlSlots,dataSlots,saved]) mem2
  have p2 : u2.rip = a.b.entry + 833 := by
    change u1.rip + 9 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst833 u2
  have r2 := at_inst833 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 836 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst836 u3
  have r3 := at_inst836 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 841 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),
    ⟨⟨f4,p4,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,h.packet,
      loc32.trans (show cell os.profile a.b 32 = refKind os.profile a.b by cases os <;> rfl)⟩,?_⟩
  refine Scoped.cons (g.observed (d := 815)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 32,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 824)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 40,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 833)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 836)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupRecord (e : Loaded l a) (c : Recorded) (h : Active a s (refStart c) n)
    (bank : Prepared a m s c.control) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b c) s t ∧
      BeforeRecord a m n c t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b c) := by
  cases c
  · exact setup_done e h bank
  · exact setup_retire e h bank
  · exact setup_data e h bank
  · exact setup_streams e h bank

end Quic.AppFrames.X86_64
