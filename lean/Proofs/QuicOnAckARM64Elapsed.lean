import Proofs.QuicOnAckARM64ClockCheck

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

def orderedCheckLog (b : Buffers) : List Event :=
  [⟨b.entry+568,4,[]⟩,
   ⟨b.entry+572,4,[]⟩]

theorem orderedCheckScope (e : Loaded l a) : Scoped os.profile a.b (orderedCheckLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 568)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem orderedCheck (e : Loaded l a) (h : Sweep a q k m u z s 568)
    (now : reg s 9 = receivedAt a.b u) (sent : reg s 10 = v) :
    ∃ t, Path engine os.profile a.b (orderedCheckLog a.b) s t ∧
      Sweep a q k m u z t (if (receivedAt a.b u).toNat < v.toNat then 616 else 576) ∧
      reg t 9 = receivedAt a.b u - v := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+568 := act.pc
  have r0 := at_inst568 (s := u0) e act.frame act.live p0
  let u1 := inst568 u0
  change Path engine os.profile a.b [⟨a.b.entry+568,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+572 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : ConditionHolds .CC u1.pstate = decide ((receivedAt a.b u).toNat < v.toNat) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).2 = _
    rw [unsignedBelow,now,sent]
  have diff : reg u1 9 = receivedAt a.b u - v := by
    change (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).1 = _
    rw [now,sent]
    simp [AddWithCarry64,BitVec.setWidth_add,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add]
    bv_omega
  have r1 := at_inst572 (s := u1) e act.frame act.live p1
  simp only [inst572,check,decide_eq_true_eq] at r1
  by_cases take : (receivedAt a.b u).toNat < v.toNat
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+(44) = a.b.entry+616 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+616}
    change Path engine os.profile a.b [⟨a.b.entry+572,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,diff⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+(4) = a.b.entry+576 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+576}
    change Path engine os.profile a.b [⟨a.b.entry+572,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,diff⟩

end Quic.OnAck.ARM64
