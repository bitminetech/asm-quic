import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutX86RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86RecordSites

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

variable {m : Bytes} {n : Nat}

def refSlots (a : Invocation os) (c : Control) := (40,c.kind)::controlSlots a

def refStart : Control → Nat
  | .reset => 364
  | .stop => 600
  | .credit => 845

structure BeforeRecord (a : Invocation os) (m : Bytes) (n : Nat)
    (c : Control) (s : Cpu) : Prop where
  active : Active a s (callOffset (recordCall c)) n
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  kind : s.regs.rdi = (refKind os.profile a.b)
  generation : s.regs.rsi = (a.b.stream)
  slot : s.regs.rdx = (refSlot os.profile a.b)
  packet : s.regs.rcx = (a.b.packet)

def refSetupLog (p : Profile) (b : Buffers) : Control → List Event
  | .reset =>
    [⟨b.entry+364,9,[(.write,cell p b 40,8)]⟩,
     ⟨b.entry+373,5,[]⟩,
     ⟨b.entry+378,4,[]⟩,
     ⟨b.entry+382,5,[]⟩,
     ⟨b.entry+387,3,[]⟩]
  | .stop =>
    [⟨b.entry+600,9,[(.write,cell p b 40,8)]⟩,
     ⟨b.entry+609,5,[]⟩,
     ⟨b.entry+614,4,[]⟩,
     ⟨b.entry+618,5,[]⟩,
     ⟨b.entry+623,3,[]⟩]
  | .credit =>
    [⟨b.entry+845,9,[(.write,cell p b 40,8)]⟩,
     ⟨b.entry+854,5,[]⟩,
     ⟨b.entry+859,4,[]⟩,
     ⟨b.entry+863,5,[]⟩,
     ⟨b.entry+868,3,[]⟩]

private theorem setup_reset (e : Loaded l a) (h : Active a s 364 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .reset) s t ∧
      BeforeRecord a m n .reset t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .reset) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 364 := h.pc
  have f0 := h.frame
  let u1 := inst364 s
  have loc : s.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp]; rfl
  have r0 := at_inst364 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+40,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 7) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 40) (w := 7) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 373 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst373 u1
  have r1 := at_inst373 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 378 := by
    change u1.rip + 5 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst378 u2
  have r2 := at_inst378 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 382 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst382 u3
  have r3 := at_inst382 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 387 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst387 u4
  have r4 := at_inst387 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 390 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,loc.trans (show cell os.profile a.b 40 = refKind os.profile a.b by cases os <;> rfl),h.stream,?_,h.packet⟩,?_⟩
  · change s.regs.rsp+88 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 373)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 378)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 382)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 387)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_stop (e : Loaded l a) (h : Active a s 600 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .stop) s t ∧
      BeforeRecord a m n .stop t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .stop) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 600 := h.pc
  have f0 := h.frame
  let u1 := inst600 s
  have loc : s.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp]; rfl
  have r0 := at_inst600 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+40,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 8) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 40) (w := 8) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 609 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst609 u1
  have r1 := at_inst609 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 614 := by
    change u1.rip + 5 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst614 u2
  have r2 := at_inst614 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 618 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst618 u3
  have r3 := at_inst618 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 623 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst623 u4
  have r4 := at_inst623 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 626 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,loc.trans (show cell os.profile a.b 40 = refKind os.profile a.b by cases os <;> rfl),h.stream,?_,h.packet⟩,?_⟩
  · change s.regs.rsp+88 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 609)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 614)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 618)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 623)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem setup_credit (e : Loaded l a) (h : Active a s 845 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b .credit) s t ∧
      BeforeRecord a m n .credit t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b .credit) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 40) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 845 := h.pc
  have f0 := h.frame
  let u1 := inst845 s
  have loc : s.regs.rsp+40 = cell os.profile a.b 40 := by
    change s.regs.rsp+40 = _
    rw [h.sp]; rfl
  have r0 := at_inst845 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,9,[(.write,s.regs.rsp+40,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  obtain ⟨f1,mem⟩ := store_at e f0 (t := u1) (w := 4) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 40) (w := 4) g
    (by cases os <;> decide) (by decide) (by simp [controlSlots,saved]) mem
  have p1 : u1.rip = a.b.entry + 854 := by
    change s.rip + 9 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst854 u1
  have r1 := at_inst854 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.rip = a.b.entry + 859 := by
    change u1.rip + 5 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst859 u2
  have r2 := at_inst859 (s := u2) e f2 h.live p2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have f3 : Framed a u3 := f2
  have p3 : u3.rip = a.b.entry + 863 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst863 u3
  have r3 := at_inst863 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have f4 : Framed a u4 := f3
  have p4 : u4.rip = a.b.entry + 868 := by
    change u3.rip + 5 = _
    rw [p3,BitVec.add_assoc]; rfl
  let u5 := inst868 u4
  have r4 := at_inst868 (s := u4) e f4 h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have f5 : Framed a u5 := f4
  have p5 : u5.rip = a.b.entry + 871 := by
    change u4.rip + 3 = _
    rw [p4,BitVec.add_assoc]; rfl
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨f5,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,pushed,loc.trans (show cell os.profile a.b 40 = refKind os.profile a.b by cases os <;> rfl),h.stream,?_,h.packet⟩,?_⟩
  · change s.regs.rsp+88 = _
    rw [h.sp];cases os <;> rfl
  refine Scoped.cons (g.observed (d := 845)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 40,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 854)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 859)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 863)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 868)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setupRecord (e : Loaded l a) (c : Control) (h : Active a s (refStart c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a)) :
    ∃ t, Path engine os.profile a.b (refSetupLog os.profile a.b c) s t ∧
      BeforeRecord a m n c t ∧ Scoped os.profile a.b (refSetupLog os.profile a.b c) := by
  cases c
  · exact setup_reset e h bank
  · exact setup_stop e h bank
  · exact setup_credit e h bank

end Quic.StreamOut.X86_64
