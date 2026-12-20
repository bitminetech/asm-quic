import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Unsent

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
variable {n : Nat}

def loadStreamLimitLog (b : Buffers) : List Event :=
  [⟨b.entry+980,4,[(.read,b.stream+120,8)]⟩,
   ⟨b.entry+984,4,[]⟩,
   ⟨b.entry+988,4,[]⟩]

theorem loadStreamLimitScope (e : Loaded l a) : Scoped os.profile a.b (loadStreamLimitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 980)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+120,8)) (show reads os.profile a.b (a.b.stream+120) 8 from
        .inl (g.streamRead (i := 120) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 984)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 988)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem clampStream (e : Loaded l a) (src : CreditAt a s q 980 n)
    (data : LiveWords a.b q s.mem.read64) :
    ∃ t, Path engine os.profile a.b (loadStreamLimitLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 992 n ∧ (reg t 12).toNat = (a.b.q.txMax - q.sent) := by
  have h := src.active
  have p0 : s.pc = a.b.entry+980 := h.pc
  have cap : (s.mem.read64 (reg s 20+120)).toNat = a.b.q.txMax := by
    rw [h.stream];exact data.tx
  have used : (reg s 10).toNat = q.sent := src.sent
  let u1 := inst980 s
  have r0 := at_inst980 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [show reg s 20 = a.b.stream from h.stream];exact .inl (e.geometry.streamRead (i := 120) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+980,4,[(.read,reg s 20+120,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry+984 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst984 u1
  have r1 := at_inst984 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+984,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+988 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst988 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+988,4,[]⟩] u2 (inst988 u2) at r2
  have path : Path engine os.profile a.b (loadStreamLimitLog a.b) s (inst988 u2) :=
    r0.append (r1.append (r2))
  have pc : u2.pc+4 = a.b.entry+992 := by rw [p2,BitVec.add_assoc];rfl
  refine ⟨_,path,rfl,⟨⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.sent,src.last,src.bytesLeft⟩,?_⟩
  change (if ConditionHolds .CC (AddWithCarry64 (s.mem.read64 (reg s 20+120)) (~~~(reg s 10)) true).2
    then (0 : Address) else s.mem.read64 (reg s 20+120) - reg s 10).toNat = _
  simp only [unsignedBelow,decide_eq_true_eq]
  exact wordClamp cap used

end Quic.StreamOut.ARM64
