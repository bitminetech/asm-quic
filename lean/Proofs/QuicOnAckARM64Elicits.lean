import Proofs.QuicOnAckARM64SaveSend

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

def elicitsLog (b : Buffers) : List Event :=
  [⟨b.entry+444,4,[]⟩,
   ⟨b.entry+448,4,[]⟩,
   ⟨b.entry+452,4,[]⟩]

theorem elicitsScope (e : Loaded l a) : Scoped os.profile a.b (elicitsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem elicits (e : Loaded l a) (h : Pending a q k m u z v n row s 444) :
    ∃ t, Path engine os.profile a.b (elicitsLog a.b) s t ∧
      Pending a q k m u z v n row t (if (row.info >>> 24) &&& 2 = 0 then 460 else 456) := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+444 := act.pc
  have r0 := at_inst444 (s := u0) e act.frame act.live p0
  let u1 := inst444 u0
  change Path engine os.profile a.b [⟨a.b.entry+444,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+448 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst448 (s := u1) e act.frame act.live p1
  let u2 := inst448 u1
  change Path engine os.profile a.b [⟨a.b.entry+448,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+452 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .EQ u2.pstate = decide ((row.info >>> 24) &&& 2 = 0) := by
    change ((evalBitfield .W64 .UBFM (reg s 12) (reg s 9) 24 63 &&& 2) == 0) = _
    rw [h.1.info]
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    have mask (x : Address) : (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 40 - 1)) &&& 2 = x &&& 2 := by
      rw [BitVec.and_assoc];rfl
    apply Bool.eq_iff_iff.mpr
    simp [evalBitfield,eq,mask]
  have r2 := at_inst452 (s := u2) e act.frame act.live p2
  simp only [inst452,test,decide_eq_true_eq] at r2
  by_cases take : (row.info >>> 24) &&& 2 = 0
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(8) = a.b.entry+460 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+460}
    change Path engine os.profile a.b [⟨a.b.entry+452,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.1.cursor.sweep.bank,h.1.cursor.sweep.batch,h.1.cursor.sweep.selected⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+456 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+456}
    change Path engine os.profile a.b [⟨a.b.entry+452,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.1.cursor.sweep.bank,h.1.cursor.sweep.batch,h.1.cursor.sweep.selected⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩⟩

end Quic.OnAck.ARM64
