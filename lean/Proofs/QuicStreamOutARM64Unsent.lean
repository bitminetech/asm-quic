import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64LimitSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

open Arm64
theorem cmpLS (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have lt := unsignedBelow x y
  have ne := cmpNE x y
  have hi : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 =
      ((!ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2) &&
      ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  change (!ConditionHolds .HI _) = _
  rw [hi,lt,ne]
  have eq : x ≠ y ↔ x.toNat ≠ y.toNat := not_congr BitVec.toNat_inj.symm
  simp only [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.and_eq_false_iff,Bool.not_eq_false']
  omega

structure CreditAt (a : Invocation os) (s : Arm64.State) (q : Quic.StreamOut.State)
    (pc amount : Nat) : Prop where
  active : Active a s pc q.wire.length
  sent : (reg s 10).toNat = q.sent
  last : (reg s 11).toNat = a.b.q.queue.written
  bytesLeft : (reg s 2).toNat = amount

def unsentLog (b : Buffers) : List Event :=
  [⟨b.entry+968,4,[(.read,b.stream+104,8)]⟩,
   ⟨b.entry+972,4,[(.read,b.stream+96,8)]⟩,
   ⟨b.entry+976,4,[]⟩]

theorem unsentScope (e : Loaded l a) : Scoped os.profile a.b (unsentLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 968)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+104,8)) (show reads os.profile a.b (a.b.stream+104) 8 from
        .inl (g.streamRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 972)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+96,8)) (show reads os.profile a.b (a.b.stream+96) 8 from
        .inl (g.streamRead (i := 96) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 976)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem unsent (e : Loaded l a) (src : DataAt a s 968 q) (prior : Prior a.b.q q) :
    ∃ t, Path engine os.profile a.b (unsentLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 980 (a.b.q.queue.written - q.sent) := by
  have h := src.1
  have data := src.words e
  have p0 : s.pc = a.b.entry+968 := h.pc
  have sent : (s.mem.read64 (reg s 20+104)).toNat = q.sent := by
    rw [h.stream];exact data.sent
  have last : (s.mem.read64 (reg s 20+96)).toNat = a.b.q.queue.written := by
    rw [h.stream];exact data.written
  let u1 := inst968 s
  have r0 := at_inst968 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [show reg s 20 = a.b.stream from h.stream];exact .inl (e.geometry.streamRead (i := 104) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+968,4,[(.read,reg s 20+104,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry+972 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst972 u1
  have r1 := at_inst972 (s := u1) e h.frame h.live p1
    (h.frame.read e _ _ (by rw [show reg u1 20 = a.b.stream from h.stream];exact .inl (e.geometry.streamRead (i := 96) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+972,4,[(.read,reg s 20+96,8)]⟩] u1 u2 at r1
  rw [h.stream] at r1
  have p2 : u2.pc = a.b.entry+976 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst976 u2
  have r2 := at_inst976 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+976,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+980 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  exact ⟨_,r0.append (r1.append r2),rfl,
    ⟨h.frame,p3,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,
    sent,last,wordSub last sent (initialCredit e.geometry prior).1⟩

end Quic.StreamOut.ARM64
