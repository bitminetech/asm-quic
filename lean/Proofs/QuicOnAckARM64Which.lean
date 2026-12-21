import Proofs.QuicOnAckARM64Trailer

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

def whichLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+200,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+204,4,[]⟩,
   ⟨b.entry+208,4,[]⟩,
   ⟨b.entry+212,4,[]⟩]

theorem whichScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (whichLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem which (e : Loaded l a) (h : Walking a q k m u z v n s 200) (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (whichLog a.b v) s t ∧
      Walking a q k m u z v n t (if row.space ≠ q.space then 308 else 216) ∧ reg t 11 = row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+200 := act.pc
  have val : s.mem.read64 (reg s 9+16) = row.info := by
    erw [h.ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst200 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [h.ptr];exact .inl hit))
  let u1 := inst200 u0
  change Path engine os.profile a.b [⟨a.b.entry+200,4,[(.read,reg u0 9+16,8)]⟩] u0 u1 at r0
  rw [h.ptr] at r0
  have p1 : u1.pc = a.b.entry+204 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst204 (s := u1) e act.frame act.live p1
  let u2 := inst204 u1
  change Path engine os.profile a.b [⟨a.b.entry+204,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+208 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst208 (s := u2) e act.frame act.live p2
  let u3 := inst208 u2
  change Path engine os.profile a.b [⟨a.b.entry+208,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+212 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have check : ConditionHolds .NE u3.pstate = decide (row.space ≠ q.space) := by
    change ConditionHolds .NE (AddWithCarry64 (s.mem.read64 (reg s 9+16) &&& 3) (~~~(reg s 20)) true).2 = _
    rw [cmpNE,val,act.space];rfl
  have r3 := at_inst212 (s := u3) e act.frame act.live p3
  simp only [inst212,check,decide_eq_true_eq] at r3
  by_cases take : row.space ≠ q.space
  · rw [if_pos take] at r3 ⊢
    have tgt : u3.pc+(96) = a.b.entry+308 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with pc := a.b.entry+308}
    change Path engine os.profile a.b [⟨a.b.entry+212,4,[]⟩] u3 t at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.ptr,h.left⟩,val⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.pc+(4) = a.b.entry+216 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with pc := a.b.entry+216}
    change Path engine os.profile a.b [⟨a.b.entry+212,4,[]⟩] u3 t at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.ptr,h.left⟩,val⟩

end Quic.OnAck.ARM64
