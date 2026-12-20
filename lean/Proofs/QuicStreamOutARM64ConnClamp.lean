import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64StreamClamp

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

def loadConnLimitLog (b : Buffers) : List Event :=
  [⟨b.entry+1000,4,[(.read,b.connection+2112,8)]⟩,
   ⟨b.entry+1004,4,[(.read,b.connection+2120,8)]⟩,
   ⟨b.entry+1008,4,[]⟩,
   ⟨b.entry+1012,4,[]⟩]

theorem loadConnLimitScope (e : Loaded l a) : Scoped os.profile a.b (loadConnLimitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1000)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2112,8)) (show reads os.profile a.b (a.b.connection+2112) 8 from
        .inl (g.connectionRead (i := 2112) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1004)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2120,8)) (show reads os.profile a.b (a.b.connection+2120) 8 from
        .inl (g.connectionRead (i := 2120) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1008)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1012)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem clampConn (e : Loaded l a) (src : CreditAt a s q 1000 n)
    (data : LiveWords a.b q s.mem.read64) :
    ∃ t, Path engine os.profile a.b (loadConnLimitLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q 1016 n ∧ (reg t 12).toNat = (a.b.q.connMax - q.connSent) := by
  have h := src.active
  have p0 : s.pc = a.b.entry+1000 := h.pc
  have cap : (s.mem.read64 (reg s 19+2112)).toNat = a.b.q.connMax := by
    rw [h.connection];exact data.limit
  have used : (s.mem.read64 (reg s 19+2120)).toNat = q.connSent := by
    rw [h.connection];exact data.charged
  let u1 := inst1000 s
  have r0 := at_inst1000 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [show reg s 19 = a.b.connection from h.connection];exact .inl (e.geometry.connectionRead (i := 2112) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+1000,4,[(.read,reg s 19+2112,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry+1004 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1004 u1
  have r1 := at_inst1004 (s := u1) e h.frame h.live p1
    (h.frame.read e _ _ (by rw [show reg u1 19 = a.b.connection from h.connection];exact .inl (e.geometry.connectionRead (i := 2120) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+1004,4,[(.read,reg s 19+2120,8)]⟩] u1 u2 at r1
  rw [h.connection] at r1
  have p2 : u2.pc = a.b.entry+1008 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1008 u2
  have r2 := at_inst1008 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+1008,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+1012 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1012 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+1012,4,[]⟩] u3 (inst1012 u3) at r3
  have path : Path engine os.profile a.b (loadConnLimitLog a.b) s (inst1012 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have pc : u3.pc+4 = a.b.entry+1016 := by rw [p3,BitVec.add_assoc];rfl
  refine ⟨_,path,rfl,⟨⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.sent,src.last,src.bytesLeft⟩,?_⟩
  change (if ConditionHolds .CC (AddWithCarry64 (s.mem.read64 (reg s 19+2112)) (~~~(s.mem.read64 (reg s 19+2120))) true).2
    then (0 : Address) else s.mem.read64 (reg s 19+2112) - s.mem.read64 (reg s 19+2120)).toNat = _
  simp only [unsignedBelow,decide_eq_true_eq]
  exact wordClamp cap used

end Quic.StreamOut.ARM64
