import Proofs.QuicOnAckARM64GetSlot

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

def retireFlagLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+372,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+376,4,[]⟩,
   ⟨b.entry+380,4,[]⟩]

theorem retireFlagScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (retireFlagLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 372)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retireFlag (e : Loaded l a) (h : Indexed a q k m u z n s 372)
    (ptr : reg s 0 = v) (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (retireFlagLog a.b v) s t ∧
      Indexed a q k m u z n t (if row.info &&& 16777216 = 0 then 324 else 384) ∧
      reg t 0 = v ∧ reg t 9 = row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+372 := act.pc
  have val : s.mem.read64 (reg s 0+16) = row.info := by
    erw [ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst372 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [ptr];exact .inl hit))
  let u1 := inst372 u0
  change Path engine os.profile a.b [⟨a.b.entry+372,4,[(.read,reg u0 0+16,8)]⟩] u0 u1 at r0
  rw [ptr] at r0
  have p1 : u1.pc = a.b.entry+376 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst376 (s := u1) e act.frame act.live p1
  let u2 := inst376 u1
  change Path engine os.profile a.b [⟨a.b.entry+376,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+380 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : ConditionHolds .EQ u2.pstate = decide (row.info &&& 16777216 = 0) := by
    change (((s.mem.read64 (reg s 0+16)) &&& 16777216) == 0) = _
    rw [val];exact Bool.eq_iff_iff.mpr (by simp)
  have r2 := at_inst380 (s := u2) e act.frame act.live p2
  simp only [inst380,check,decide_eq_true_eq] at r2
  by_cases take : row.info &&& 16777216 = 0
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(-56) = a.b.entry+324 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+324}
    change Path engine os.profile a.b [⟨a.b.entry+380,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩,ptr,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+384 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+384}
    change Path engine os.profile a.b [⟨a.b.entry+380,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩,ptr,val⟩

def growthFlagLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+692,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+696,4,[]⟩,
   ⟨b.entry+700,4,[]⟩]

theorem growthFlagScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (growthFlagLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 692)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 696)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 700)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthFlag (e : Loaded l a) (h : Indexed a q k m u z n s 692)
    (ptr : reg s 0 = v) (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (growthFlagLog a.b v) s t ∧
      Indexed a q k m u z n t (if row.info &&& 134217728 = 0 then 644 else 704) ∧
      reg t 0 = v ∧ reg t 9 = row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+692 := act.pc
  have val : s.mem.read64 (reg s 0+16) = row.info := by
    erw [ptr,read_word _ _ fit]
    exact (h.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst692 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [ptr];exact .inl hit))
  let u1 := inst692 u0
  change Path engine os.profile a.b [⟨a.b.entry+692,4,[(.read,reg u0 0+16,8)]⟩] u0 u1 at r0
  rw [ptr] at r0
  have p1 : u1.pc = a.b.entry+696 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst696 (s := u1) e act.frame act.live p1
  let u2 := inst696 u1
  change Path engine os.profile a.b [⟨a.b.entry+696,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+700 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : ConditionHolds .EQ u2.pstate = decide (row.info &&& 134217728 = 0) := by
    change (((s.mem.read64 (reg s 0+16)) &&& 134217728) == 0) = _
    rw [val];exact Bool.eq_iff_iff.mpr (by simp)
  have r2 := at_inst700 (s := u2) e act.frame act.live p2
  simp only [inst700,check,decide_eq_true_eq] at r2
  by_cases take : row.info &&& 134217728 = 0
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(-56) = a.b.entry+644 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+644}
    change Path engine os.profile a.b [⟨a.b.entry+700,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩,ptr,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+704 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+704}
    change Path engine os.profile a.b [⟨a.b.entry+700,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩,ptr,val⟩

end Quic.OnAck.ARM64
