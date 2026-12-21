import Proofs.QuicOnAckARM64SampleGate
import Proofs.QuicOnAckTimeSet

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

def clockCheckLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+552,4,[(.read,b.arena+208,8)]⟩,
   ⟨b.entry+556,4,[(.read,b.fp p,8)]⟩,
   ⟨b.entry+560,4,[]⟩,
   ⟨b.entry+564,4,[]⟩]

theorem clockCheckScope (e : Loaded l a) : Scoped os.profile a.b (clockCheckLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 552)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena+208,8)) (.inl g.clockAccess))) ?_
  refine Scoped.cons (g.observed (d := 556)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.fp os.profile,8)) (by simpa [cell] using (show reads os.profile a.b (cell os.profile a.b 0) 8 from .inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))))))) ?_
  refine Scoped.cons (g.observed (d := 560)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 564)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem clockCheck (e : Loaded l a) (h : Sweep a q k m u z s 552) (stamp : z.stamp = some v) :
    ∃ t, Path engine os.profile a.b (clockCheckLog os.profile a.b) s t ∧
      Sweep a q k m u z t (if receivedAt a.b u = -1 then 616 else 568) ∧
      reg t 9 = receivedAt a.b u ∧ reg t 10 = v := by
  have act := h.active
  let u0 := s
  have g := e.geometry
  have hit := g.clockAccess
  have fit := subvalid g.state hit
  have p0 : u0.pc = a.b.entry+552 := act.pc
  have now : s.mem.read64 (reg s 27+208) = receivedAt a.b u := by
    erw [act.arena,read_word _ _ fit]
    exact h.bank.stateWord g hit
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have seen : (0,v) ∈ localSlots a q k m z := by simp [localSlots,stamp]
  have slot := (h.bank.aligned _ _ seen).1
  have value := h.bank.value _ _ seen
  simp [cell] at slot value
  have stack : Quic.HeapFree.Registered.inside (a.b.stack os.profile) (a.b.fp os.profile) 8 :=
    Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) slot
  have savedTime : s.mem.read64 s.sp = v := by
    erw [act.sp,read_word _ _ (subvalid g.scratch slot)]
    exact value
  have r0 := at_inst552 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.arena];exact .inl hit))
  let u1 := inst552 u0
  change Path engine os.profile a.b [⟨a.b.entry+552,4,[(.read,reg u0 27+208,8)]⟩] u0 u1 at r0
  rw [act.arena] at r0
  have p1 : u1.pc = a.b.entry+556 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst556 (s := u1) e act.frame act.live p1 al (act.frame.read e _ _ (by change reads _ _ s.sp 8;rw [act.sp];exact .inr (.inr (.inr stack))))
  let u2 := inst556 u1
  change Path engine os.profile a.b [⟨a.b.entry+556,4,[(.read,u0.sp,8)]⟩] u1 u2 at r1
  rw [act.sp] at r1
  have p2 : u2.pc = a.b.entry+560 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst560 (s := u2) e act.frame act.live p2
  let u3 := inst560 u2
  change Path engine os.profile a.b [⟨a.b.entry+560,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+564 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have check : ConditionHolds .EQ u3.pstate = decide (receivedAt a.b u = -1) := by
    change ConditionHolds .EQ (AddWithCarry64 (s.mem.read64 (reg s 27+208)) 1 false).2 = _
    rw [now]
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds,AddWithCarry64,← BitVec.toNat_inj]
    all_goals omega
  have r3 := at_inst564 (s := u3) e act.frame act.live p3
  simp only [inst564,check,decide_eq_true_eq] at r3
  by_cases take : receivedAt a.b u = -1
  · rw [if_pos take] at r3 ⊢
    have tgt : u3.pc+(52) = a.b.entry+616 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with pc := a.b.entry+616}
    change Path engine os.profile a.b [⟨a.b.entry+564,4,[]⟩] u3 t at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,now,savedTime⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.pc+(4) = a.b.entry+568 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r3
    let t := {u3 with pc := a.b.entry+568}
    change Path engine os.profile a.b [⟨a.b.entry+564,4,[]⟩] u3 t at r3
    exact ⟨t,r0.append (r1.append (r2.append (r3))),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,now,savedTime⟩

end Quic.OnAck.ARM64
