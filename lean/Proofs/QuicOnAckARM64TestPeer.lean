import Proofs.QuicOnAckARM64PeerPointer
import Proofs.QuicOnAckARM64Compare

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

def testPeerLog (b : Buffers) : List Event :=
  [⟨b.entry+808,4,[(.read,SpaceID.evidence.ptr b+16,8)]⟩,
   ⟨b.entry+812,4,[]⟩,
   ⟨b.entry+816,4,[]⟩]

theorem testPeerScope (e : Loaded l a) : Scoped os.profile a.b (testPeerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 808)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,SpaceID.evidence.ptr a.b+16,8)) (.inl (g.priorHit .evidence)))) ?_
  refine Scoped.cons (g.observed (d := 812)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 816)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem testPeer (e : Loaded l a) (h : Late a q u s 808)
    (ptr : reg s 0 = (SpaceID.evidence.ptr a.b)) :
    ∃ t, Path engine os.profile a.b (testPeerLog a.b) s t ∧
      Late a q u t (if prior a.b u .evidence = -1 then 824 else 820) := by
  have g := e.geometry
  have act := h.active
  have hit := g.priorHit .evidence
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+808 := act.pc
  have val : s.mem.read64 (reg s 0+16) = prior a.b u .evidence := by
    rw [ptr]
    exact (read_word _ _ fit).trans (h.bank.prior g .evidence)
  have r0 := at_inst808 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [ptr];exact .inl hit))
  let u1 := inst808 u0
  change Path engine os.profile a.b [⟨a.b.entry+808,4,[(.read,reg s 0+16,8)]⟩] u0 u1 at r0
  rw [ptr] at r0
  have p1 : u1.pc = a.b.entry+812 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst812 (s := u1) e act.frame act.live p1
  let u2 := inst812 u1
  change Path engine os.profile a.b [⟨a.b.entry+812,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+816 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : ConditionHolds .EQ u2.pstate = decide (prior a.b u .evidence = -1) := by
    change ConditionHolds .EQ (AddWithCarry64 (s.mem.read64 (reg s 0+16)) 1 false).2 = _
    rw [val]
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds,AddWithCarry64,← BitVec.toNat_inj]
    all_goals omega
  have r2 := at_inst816 (s := u2) e act.frame act.live p2
  simp only [inst816,check,decide_eq_true_eq] at r2
  by_cases take : prior a.b u .evidence = -1
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(8) = a.b.entry+824 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+824}
    change Path engine os.profile a.b [⟨a.b.entry+816,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+820 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+820}
    change Path engine os.profile a.b [⟨a.b.entry+816,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank⟩

end Quic.OnAck.ARM64
