import Proofs.QuicOnAckARM64RecordArgs

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.StreamFree.Registered (subinside)

def retirePointerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+360,4,[(.read,cell p b 152,8)]⟩,
   ⟨b.entry+364,4,[]⟩,
   ⟨b.entry+368,4,[]⟩]

theorem retirePointerScope (e : Loaded l a) : Scoped os.profile a.b (retirePointerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 152) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retirePointer (e : Loaded l a) (act : Active a q s 360)
    (bank : Installed os.profile a.b u (bytes s.mem) ((152,v)::scanSlots a q k m z n))
    (ix : reg s 24 = n) (batch : reg s 25 = z.flags) (sel : reg s 26 = k.ptr a.b) :
    ∃ t, Path engine os.profile a.b (retirePointerLog os.profile a.b) s t ∧
      Indexed a q k m u z (n+1) t 372 ∧ reg t 0 = (a.b.arena+v) := by
  have g := e.geometry
  have hit := g.frameWord (off := 152) (w := 8) (by cases os <;> decide) (by decide)
  let u0 := s
  have p0 : u0.pc = a.b.entry+360 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst360 (s := u0) e act.frame act.live p0 al (act.frame.read e _ _ (by rw [act.sp];exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) hit)))))
  let u1 := inst360 u0
  change Path engine os.profile a.b [⟨a.b.entry+360,4,[(.read,u0.sp+152,8)]⟩] u0 u1 at r0
  rw [act.sp] at r0
  have p1 : u1.pc = a.b.entry+364 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst364 (s := u1) e act.frame act.live p1
  let u2 := inst364 u1
  change Path engine os.profile a.b [⟨a.b.entry+364,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+368 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst368 (s := u2) e act.frame act.live p2
  let u3 := inst368 u2
  change Path engine os.profile a.b [⟨a.b.entry+368,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+372 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have val : reg u1 0 = v := by
    change s.mem.read64 (s.sp+152) = _
    rw [act.sp]
    exact (read_word _ _ (subvalid g.scratch hit)).trans (bank.value _ _ List.mem_cons_self)
  refine ⟨u3,r0.append (r1.append r2),⟨⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,bank.drop,batch,sel⟩,?_⟩,?_⟩
  · change reg s 24 + 1 = _
    rw [ix]
  · change reg u1 27 + reg u1 0 = _
    rw [val,show reg u1 27 = a.b.arena from act.arena]

def growthPointerLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+680,4,[(.read,cell p b 152,8)]⟩,
   ⟨b.entry+684,4,[]⟩,
   ⟨b.entry+688,4,[]⟩]

theorem growthPointerScope (e : Loaded l a) : Scoped os.profile a.b (growthPointerLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 680)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 152,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 152) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 684)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 688)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthPointer (e : Loaded l a) (act : Active a q s 680)
    (bank : Installed os.profile a.b u (bytes s.mem) ((152,v)::scanSlots a q k m z n))
    (ix : reg s 24 = n) (batch : reg s 25 = z.flags) (sel : reg s 26 = k.ptr a.b) :
    ∃ t, Path engine os.profile a.b (growthPointerLog os.profile a.b) s t ∧
      Indexed a q k m u z (n+1) t 692 ∧ reg t 0 = (a.b.arena+v) := by
  have g := e.geometry
  have hit := g.frameWord (off := 152) (w := 8) (by cases os <;> decide) (by decide)
  let u0 := s
  have p0 : u0.pc = a.b.entry+680 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have r0 := at_inst680 (s := u0) e act.frame act.live p0 al (act.frame.read e _ _ (by rw [act.sp];exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) hit)))))
  let u1 := inst680 u0
  change Path engine os.profile a.b [⟨a.b.entry+680,4,[(.read,u0.sp+152,8)]⟩] u0 u1 at r0
  rw [act.sp] at r0
  have p1 : u1.pc = a.b.entry+684 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst684 (s := u1) e act.frame act.live p1
  let u2 := inst684 u1
  change Path engine os.profile a.b [⟨a.b.entry+684,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+688 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst688 (s := u2) e act.frame act.live p2
  let u3 := inst688 u2
  change Path engine os.profile a.b [⟨a.b.entry+688,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+692 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have val : reg u1 0 = v := by
    change s.mem.read64 (s.sp+152) = _
    rw [act.sp]
    exact (read_word _ _ (subvalid g.scratch hit)).trans (bank.value _ _ List.mem_cons_self)
  refine ⟨u3,r0.append (r1.append r2),⟨⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,bank.drop,batch,sel⟩,?_⟩,?_⟩
  · change reg s 24 + 1 = _
    rw [ix]
  · change reg u1 27 + reg u1 0 = _
    rw [val,show reg u1 27 = a.b.arena from act.arena]

end Quic.OnAck.ARM64
