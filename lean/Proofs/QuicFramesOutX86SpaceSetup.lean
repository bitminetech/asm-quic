import Proofs.QuicFramesOutX86SpaceSites
import Proofs.QuicFramesOutX86CloseEnd
import Proofs.QuicFramesOutX86Invoke

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

variable {n : Nat}

def space2SetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+467,5,[]⟩,
   ⟨b.entry+472,8,[(.write,cell p b 128,8)]⟩,
   ⟨b.entry+480,8,[]⟩,
   ⟨b.entry+488,8,[]⟩]

theorem space2SetupScope (e : Loaded l a) : Scoped os.profile a.b (space2SetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 467)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 128,8)) (g.cellWrite (i := 128) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem space2Setup (e : Loaded l a) (h : Active a s 467 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (space2SetupLog os.profile a.b) s t ∧
      Active a t 496 n ∧
      Installed os.profile a.b m (bytes t.mem) ((128,2)::dataSlots a) ∧
      t.regs.rdi = (cell os.profile a.b 128) ∧
      t.regs.rsi = (cell os.profile a.b 136) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 128) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 467 := h.pc
  let u1 := inst467 s
  have r0 := at_inst467 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 472 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst472 u1
  have loc : u1.regs.rsp+128 = cell os.profile a.b 128 := by
    change s.regs.rsp+128 = _
    rw [h.sp]; rfl
  have r1 := at_inst472 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,8,[(.write,u1.regs.rsp+128,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨fr,mem⟩ := store_at e h.frame (t := u2) (w := 2) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 128) (w := 2) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p2 : u2.rip = a.b.entry + 480 := by
    change u1.rip + 8 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst480 u2
  have r2 := at_inst480 (s := u2) e fr h.live p2
  change Path engine os.profile a.b [⟨u2.rip,8,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 488 := by
    change u2.rip + 8 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst488 u3
  have r3 := at_inst488 (s := u3) e fr h.live p3
  change Path engine os.profile a.b [⟨u3.rip,8,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry + 496 := by
    change u3.rip + 8 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨fr,p4,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    pushed,?_,?_⟩
  · change s.regs.rsp+128 = _
    rw [h.sp]; rfl
  · change s.regs.rsp+136 = _
    rw [h.sp]; rfl

def space1SetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+532,5,[]⟩,
   ⟨b.entry+537,8,[(.write,cell p b 128,8)]⟩,
   ⟨b.entry+545,8,[]⟩,
   ⟨b.entry+553,8,[]⟩]

theorem space1SetupScope (e : Loaded l a) : Scoped os.profile a.b (space1SetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 532)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 537)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 128,8)) (g.cellWrite (i := 128) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 545)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 553)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem space1Setup (e : Loaded l a) (h : Active a s 532 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (space1SetupLog os.profile a.b) s t ∧
      Active a t 561 n ∧
      Installed os.profile a.b m (bytes t.mem) ((128,1)::dataSlots a) ∧
      t.regs.rdi = (cell os.profile a.b 128) ∧
      t.regs.rsi = (cell os.profile a.b 136) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 128) (by cases os <;> decide)
  have p0 : s.rip = a.b.entry + 532 := h.pc
  let u1 := inst532 s
  have r0 := at_inst532 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry + 537 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst537 u1
  have loc : u1.regs.rsp+128 = cell os.profile a.b 128 := by
    change s.regs.rsp+128 = _
    rw [h.sp]; rfl
  have r1 := at_inst537 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,8,[(.write,u1.regs.rsp+128,8)]⟩] u1 u2 at r1
  rw [p1,loc] at r1
  obtain ⟨fr,mem⟩ := store_at e h.frame (t := u2) (w := 1) wr (by rw [← loc];rfl)
  have pushed := bank.push (i := 128) (w := 1) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have p2 : u2.rip = a.b.entry + 545 := by
    change u1.rip + 8 = _
    rw [p1,BitVec.add_assoc]; rfl
  let u3 := inst545 u2
  have r2 := at_inst545 (s := u2) e fr h.live p2
  change Path engine os.profile a.b [⟨u2.rip,8,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry + 553 := by
    change u2.rip + 8 = _
    rw [p2,BitVec.add_assoc]; rfl
  let u4 := inst553 u3
  have r3 := at_inst553 (s := u3) e fr h.live p3
  change Path engine os.profile a.b [⟨u3.rip,8,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry + 561 := by
    change u3.rip + 8 = _
    rw [p3,BitVec.add_assoc]; rfl
  refine ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨fr,p4,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    pushed,?_,?_⟩
  · change s.regs.rsp+128 = _
    rw [h.sp]; rfl
  · change s.regs.rsp+136 = _
    rw [h.sp]; rfl

end Quic.FramesOut.X86_64
