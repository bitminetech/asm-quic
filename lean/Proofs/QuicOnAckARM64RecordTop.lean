import Proofs.QuicOnAckARM64RecordFlags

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

def recordTopLog (b : Buffers) : List Event :=
  [⟨b.entry+460,4,[(.read,b.ranges+8,8)]⟩,
   ⟨b.entry+464,4,[]⟩,
   ⟨b.entry+468,4,[]⟩]

theorem recordTopScope (e : Loaded l a) (fit : 16 ≤ a.b.rangeExtent) : Scoped os.profile a.b (recordTopLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 460)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.ranges+8,8)) (.inr (.inr (.inl (g.rangeHit (d := 8) fit)))))) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 468)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem recordTop (e : Loaded l a) (h : Pending a q k m u z v n row s 460)
    (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine os.profile a.b (recordTopLog a.b) s t ∧
      Pending a q k m u z v n row t (if row.number ≠ largest a.b u then 484 else 472) := by
  have g := e.geometry
  have act := h.1.cursor.sweep.active
  have hit := g.rangeHit (d := 8) fit
  have size8 := subvalid g.pairs hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+460 := act.pc
  have val : s.mem.read64 (reg s 21+8) = largest a.b u := by
    erw [act.ranges,read_word _ _ size8]
    exact h.1.cursor.sweep.bank.largest g fit
  have r0 := at_inst460 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.ranges];exact .inr (.inr (.inl hit))))
  let u1 := inst460 u0
  change Path engine os.profile a.b [⟨a.b.entry+460,4,[(.read,reg u0 21+8,8)]⟩] u0 u1 at r0
  rw [act.ranges] at r0
  have p1 : u1.pc = a.b.entry+464 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst464 (s := u1) e act.frame act.live p1
  let u2 := inst464 u1
  change Path engine os.profile a.b [⟨a.b.entry+464,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+468 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : ConditionHolds .NE u2.pstate = decide (row.number ≠ largest a.b u) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 10) (~~~(s.mem.read64 (reg s 21+8))) true).2 = _
    rw [cmpNE,val,h.2]
  have r2 := at_inst468 (s := u2) e act.frame act.live p2
  simp only [inst468,check,decide_eq_true_eq] at r2
  by_cases take : row.number ≠ largest a.b u
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(16) = a.b.entry+484 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+484}
    change Path engine os.profile a.b [⟨a.b.entry+468,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.1.cursor.sweep.bank,h.1.cursor.sweep.batch,h.1.cursor.sweep.selected⟩,
      h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+472 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+472}
    change Path engine os.profile a.b [⟨a.b.entry+468,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.1.cursor.sweep.bank,h.1.cursor.sweep.batch,h.1.cursor.sweep.selected⟩,
      h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩

end Quic.OnAck.ARM64
