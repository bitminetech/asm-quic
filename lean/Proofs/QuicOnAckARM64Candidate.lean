import Proofs.QuicOnAckARM64RecordFlag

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

def recordSpace (row : Receipt) := (row.info >>> 16) &&& 255

structure Candidate (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (row : Receipt) (s : Arm64.State) (pc : Nat) : Prop where
  cursor : Indexed a q k m u z n s pc
  ptr : reg s 0 = v
  info : reg s 9 = row.info

abbrev Pending (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (row : Receipt) (s : Arm64.State) (pc : Nat) : Prop :=
  Candidate a q k m u z v n row s pc ∧ reg s 10 = row.number

def packetKeyLog (b : Buffers) : List Event :=
  [⟨b.entry+384,4,[]⟩,
   ⟨b.entry+388,4,[]⟩,
   ⟨b.entry+392,4,[]⟩]

theorem packetKeyScope (e : Loaded l a) : Scoped os.profile a.b (packetKeyLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem packetKey (e : Loaded l a) (h : Candidate a q k m u z v n row s 384) :
    ∃ t, Path engine os.profile a.b (packetKeyLog a.b) s t ∧
      Candidate a q k m u z v n row t (if recordSpace row ≠ q.space then 324 else 396) := by
  have act := h.cursor.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+384 := act.pc
  have r0 := at_inst384 (s := u0) e act.frame act.live p0
  let u1 := inst384 u0
  change Path engine os.profile a.b [⟨a.b.entry+384,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+388 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst388 (s := u1) e act.frame act.live p1
  let u2 := inst388 u1
  change Path engine os.profile a.b [⟨a.b.entry+388,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+392 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : ConditionHolds .NE u2.pstate = decide (recordSpace row ≠ q.space) := by
    change ConditionHolds .NE (AddWithCarry64 (evalBitfield .W64 .UBFM (reg s 10) (reg s 9) 16 23) (~~~(reg s 20)) true).2 = _
    rw [cmpNE,h.info,act.space]
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [evalBitfield,eq,recordSpace,show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 by decide]
  have r2 := at_inst392 (s := u2) e act.frame act.live p2
  simp only [inst392,check,decide_eq_true_eq] at r2
  by_cases take : recordSpace row ≠ q.space
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(-68) = a.b.entry+324 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+324}
    change Path engine os.profile a.b [⟨a.b.entry+392,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.cursor.sweep.bank,h.cursor.sweep.batch,h.cursor.sweep.selected⟩,h.cursor.index⟩,h.ptr,h.info⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+396 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+396}
    change Path engine os.profile a.b [⟨a.b.entry+392,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.cursor.sweep.bank,h.cursor.sweep.batch,h.cursor.sweep.selected⟩,h.cursor.index⟩,h.ptr,h.info⟩

end Quic.OnAck.ARM64
