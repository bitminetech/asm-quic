import Proofs.QuicOnAckARM64TimerSites
import Proofs.QuicOnAckARM64Sweep
import Proofs.QuicOnAckARM64Tests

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

private theorem lateConfirmationMask (flags : Address) : (flags &&& 8#64) = 0#64 ↔ flags.getLsbD 3 = false := by
  have mask (i : Nat) (h : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && (2^3 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow]
    simp [h]
  constructor
  · intro clear
    have bit := congrArg (fun v : Address => v.getLsbD 3) clear
    simpa using bit
  · intro clear
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases h : 3 = i
    · subst i
      simpa using clear
    · simp [h]


private theorem lateBit3 (v : Address) : v.getLsbD 3 = decide (v &&& 8 ≠ 0) := by
  have mask : v &&& 8 = 0 ↔ v.getLsbD 3 = false := lateConfirmationMask v
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Ne,mask]
  cases v.getLsbD 3 <;> decide

variable {u : Bytes} {z : Evidence}

def resetRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+764,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+768,4,[]⟩]

theorem resetRoleScope (e : Loaded l a) : Scoped os.profile a.b (resetRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 764)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connHit (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 768)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetRole (e : Loaded l a) (h : Sweep a q k m u z s 764) :
    ∃ t, Path engine os.profile a.b (resetRoleLog a.b) s t ∧
      Sweep a q k m u z t (if wordAt u (a.b.connection+16) ≠ 0 then 820 else 772) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+764 := act.pc
  have hit := g.connHit (d := 16) (n := 8) (by decide) (by decide)
  have val : s.mem.read64 (reg s 19+16) = wordAt u (a.b.connection+16) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 16) (by decide)
  have r0 := at_inst764 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst764 u0
  change Path engine os.profile a.b [⟨a.b.entry+764,4,[(.read,reg u0 19+16,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+768 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : decide (reg u1 9 ≠ 0) = decide (wordAt u (a.b.connection+16) ≠ 0) := by
    change decide (s.mem.read64 (reg s 19+16) ≠ 0) = _
    rw [val]
  have r1 := at_inst768 (s := u1) e act.frame act.live p1
  have equal : reg u1 9 = wordAt u (a.b.connection+16) := val
  simp only [inst768,equal] at r1
  by_cases take : wordAt u (a.b.connection+16) ≠ 0
  · rw [if_pos take]
    rw [if_neg take] at r1
    have tgt : u1.pc+52 = a.b.entry+820 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+820}
    change Path engine os.profile a.b [⟨a.b.entry+768,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩
  · rw [if_neg take]
    rw [if_pos (Classical.byContradiction take)] at r1
    have tgt : u1.pc+4 = a.b.entry+772 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+772}
    change Path engine os.profile a.b [⟨a.b.entry+768,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩

def resetConfirmedLog (b : Buffers) : List Event :=
  [⟨b.entry+772,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+776,4,[]⟩]

theorem resetConfirmedScope (e : Loaded l a) : Scoped os.profile a.b (resetConfirmedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 772)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 776)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetConfirmed (e : Loaded l a) (h : Sweep a q k m u z s 772) :
    ∃ t, Path engine os.profile a.b (resetConfirmedLog a.b) s t ∧
      Sweep a q k m u z t (if wordAt u (a.b.connection+72) &&& 8 ≠ 0 then 820 else 780) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+772 := act.pc
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have val : s.mem.read64 (reg s 19+72) = wordAt u (a.b.connection+72) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 72) (by decide)
  have r0 := at_inst772 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst772 u0
  change Path engine os.profile a.b [⟨a.b.entry+772,4,[(.read,reg u0 19+72,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+776 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : (reg u1 9).getLsbD 3 = decide (wordAt u (a.b.connection+72) &&& 8 ≠ 0) := by
    change (s.mem.read64 (reg s 19+72)).getLsbD 3 = _
    rw [lateBit3,val]
  have r1 := at_inst776 (s := u1) e act.frame act.live p1
  simp only [inst776,check,decide_eq_true_eq] at r1
  by_cases take : wordAt u (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+44 = a.b.entry+820 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+820}
    change Path engine os.profile a.b [⟨a.b.entry+776,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+780 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+780}
    change Path engine os.profile a.b [⟨a.b.entry+776,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩

end Quic.OnAck.ARM64
