import Proofs.QuicOnAckARM64HistoryProbeRead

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

namespace HistoryProbe

variable {v : Held} {i : Nat} {row : Range}

def belowLog (b : Buffers) : List Event :=
  [⟨b.entry+244,4,[]⟩,
   ⟨b.entry+248,4,[]⟩]

theorem belowScope (e : Loaded l a) : Scoped os.profile a.b (belowLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem below (e : Loaded l a) (h : Cursor a q m v s 244 (i+1))
    (data : PairData a.b m i row) (lower : (reg s 15).toNat = row.smallest) (upper : (reg s 16).toNat = row.largest) :
    ∃ t, Path engine os.profile a.b (belowLog a.b) s t ∧
      Cursor a q m v t (if v.pn.toNat < row.smallest then 224 else 252) (i+1) ∧
      (reg t 16).toNat = row.largest := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+244 := act.pc
  have r0 := at_inst244 (s := u0) e act.frame act.live p0
  let u1 := inst244 u0
  change Path engine os.profile a.b [⟨a.b.entry+244,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+248 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : ConditionHolds .CC u1.pstate = decide (v.pn.toNat < row.smallest) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 12) (~~~(reg s 15)) true).2 = _
    rw [unsignedBelow,h.pn,lower]
  have r1 := at_inst248 (s := u1) e act.frame act.live p1
  simp only [inst248,test,decide_eq_true_eq] at r1
  by_cases take : v.pn.toNat < row.smallest
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+(-24) = a.b.entry+224 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+224}
    change Path engine os.profile a.b [⟨a.b.entry+248,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.mem,h.pn,h.ptr,h.progress,h.info,h.flags,h.selected,h.index⟩,upper⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+(4) = a.b.entry+252 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+252}
    change Path engine os.profile a.b [⟨a.b.entry+248,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.mem,h.pn,h.ptr,h.progress,h.info,h.flags,h.selected,h.index⟩,upper⟩

def aboveLog (b : Buffers) : List Event :=
  [⟨b.entry+252,4,[]⟩,
   ⟨b.entry+256,4,[]⟩]

theorem aboveScope (e : Loaded l a) : Scoped os.profile a.b (aboveLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem above (e : Loaded l a) (h : Cursor a q m v s 252 (i+1))
    (data : PairData a.b m i row) (upper : (reg s 16).toNat = row.largest) :
    ∃ t, Path engine os.profile a.b (aboveLog a.b) s t ∧
      Cursor a q m v t (if row.largest < v.pn.toNat then 224 else 260) (i+1) := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+252 := act.pc
  have r0 := at_inst252 (s := u0) e act.frame act.live p0
  let u1 := inst252 u0
  change Path engine os.profile a.b [⟨a.b.entry+252,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+256 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : ConditionHolds .HI u1.pstate = decide (row.largest < v.pn.toNat) := by
    rw [show ConditionHolds .HI u1.pstate = (!ConditionHolds .LS u1.pstate) by simp [ConditionHolds]]
    change (!ConditionHolds .LS (AddWithCarry64 (reg s 12) (~~~(reg s 16)) true).2) = _
    rw [cmpLE,h.pn,upper]
    by_cases le : v.pn.toNat ≤ row.largest
    · rw [decide_eq_true le,decide_eq_false (Nat.not_lt.mpr le)];rfl
    rw [decide_eq_false le,decide_eq_true (Nat.lt_of_not_ge le)];rfl
  have r1 := at_inst256 (s := u1) e act.frame act.live p1
  simp only [inst256,test,decide_eq_true_eq] at r1
  by_cases take : row.largest < v.pn.toNat
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+(-32) = a.b.entry+224 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+224}
    change Path engine os.profile a.b [⟨a.b.entry+256,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.mem,h.pn,h.ptr,h.progress,h.info,h.flags,h.selected,h.index⟩⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+(4) = a.b.entry+260 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+260}
    change Path engine os.profile a.b [⟨a.b.entry+256,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.mem,h.pn,h.ptr,h.progress,h.info,h.flags,h.selected,h.index⟩⟩


end HistoryProbe
end Quic.OnAck.ARM64
