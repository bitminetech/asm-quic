import Proofs.QuicFramesOutARM64KeySites

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

variable {n : Nat} {flags : Address}

theorem readSpaceCell (e : Loaded l a) : reads os.profile a.b (cell os.profile a.b 200) 8 :=
  .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
    (e.geometry.frameWord (off := 200) (by cases os <;> decide) (by decide)))))

def appKeyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+472,4,[(.read,cell p b 200,8)]⟩,
   ⟨b.entry+476,4,[]⟩,
   ⟨b.entry+480,4,[(.read,b.connection+1336,8)]⟩]

theorem appKeyScope (e : Loaded l a) : Scoped os.profile a.b (appKeyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 472)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 200,8)) (readSpaceCell e))) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+1336,8)) (show reads os.profile a.b (a.b.connection+1336) 8 from .inl (g.connectionRead (i := 1336) (by decide))))) ?_
  exact .empty

theorem appKey (e : Loaded l a) (h : Active a s 472 n)
    (index : s.mem.read64 (cell os.profile a.b 200) = 1336)
    (data : s.mem.read64 (a.b.connection+1336) = flags) :
    ∃ t, Path engine os.profile a.b (appKeyLog os.profile a.b) s t ∧ t.mem = s.mem ∧
      Active a t 484 n ∧ reg t 9 = flags := by
  have p0 : s.pc = a.b.entry+472 := h.pc
  let u := inst472 s
  let v := inst476 u
  let t := inst480 v
  have loc : s.sp+200 = cell os.profile a.b 200 := by rw [h.sp];rfl
  have p1 : u.pc = a.b.entry+476 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+480 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : t.pc = a.b.entry+484 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr : reg v 0 = a.b.connection+1336 := by
    change reg s 19+s.mem.read64 (s.sp+200) = _
    rw [h.connection,loc,index]
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact e.geometry.fp_aligned
  have r0 := at_inst472 e h.frame h.live p0 al
    (h.frame.read e _ _ (by rw [loc];exact readSpaceCell e))
  have r1 := at_inst476 (s := u) e h.frame h.live p1
  have r2 := at_inst480 (s := v) e h.frame h.live p2
    (h.frame.read e _ _ (by rw [addr];exact .inl (e.geometry.connectionRead (i := 1336) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+472,4,[(.read,s.sp+200,8)]⟩] s u at r0
  change Path engine os.profile a.b [⟨a.b.entry+476,4,[]⟩] u v at r1
  change Path engine os.profile a.b [⟨a.b.entry+480,4,[(.read,reg v 0,8)]⟩] v t at r2
  rw [loc] at r0
  rw [addr] at r2
  refine ⟨t,r0.append (r1.append r2),rfl,
    ⟨h.frame,p3,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  change s.mem.read64 (reg v 0) = _
  rw [addr,data]

def hsKeyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+520,4,[(.read,cell p b 200,8)]⟩,
   ⟨b.entry+524,4,[]⟩,
   ⟨b.entry+528,4,[(.read,b.connection+840,8)]⟩]

theorem hsKeyScope (e : Loaded l a) : Scoped os.profile a.b (hsKeyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 200,8)) (readSpaceCell e))) ?_
  refine Scoped.cons (g.observed (d := 524)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+840,8)) (show reads os.profile a.b (a.b.connection+840) 8 from .inl (g.connectionRead (i := 840) (by decide))))) ?_
  exact .empty

theorem hsKey (e : Loaded l a) (h : Active a s 520 n)
    (index : s.mem.read64 (cell os.profile a.b 200) = 840)
    (data : s.mem.read64 (a.b.connection+840) = flags) :
    ∃ t, Path engine os.profile a.b (hsKeyLog os.profile a.b) s t ∧ t.mem = s.mem ∧
      Active a t 532 n ∧ reg t 9 = flags := by
  have p0 : s.pc = a.b.entry+520 := h.pc
  let u := inst520 s
  let v := inst524 u
  let t := inst528 v
  have loc : s.sp+200 = cell os.profile a.b 200 := by rw [h.sp];rfl
  have p1 : u.pc = a.b.entry+524 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : v.pc = a.b.entry+528 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have p3 : t.pc = a.b.entry+532 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr : reg v 0 = a.b.connection+840 := by
    change reg s 19+s.mem.read64 (s.sp+200) = _
    rw [h.connection,loc,index]
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact e.geometry.fp_aligned
  have r0 := at_inst520 e h.frame h.live p0 al
    (h.frame.read e _ _ (by rw [loc];exact readSpaceCell e))
  have r1 := at_inst524 (s := u) e h.frame h.live p1
  have r2 := at_inst528 (s := v) e h.frame h.live p2
    (h.frame.read e _ _ (by rw [addr];exact .inl (e.geometry.connectionRead (i := 840) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+520,4,[(.read,s.sp+200,8)]⟩] s u at r0
  change Path engine os.profile a.b [⟨a.b.entry+524,4,[]⟩] u v at r1
  change Path engine os.profile a.b [⟨a.b.entry+528,4,[(.read,reg v 0,8)]⟩] v t at r2
  rw [loc] at r0
  rw [addr] at r2
  refine ⟨t,r0.append (r1.append r2),rfl,
    ⟨h.frame,p3,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,?_⟩
  change s.mem.read64 (reg v 0) = _
  rw [addr,data]

end Quic.FramesOut.ARM64
