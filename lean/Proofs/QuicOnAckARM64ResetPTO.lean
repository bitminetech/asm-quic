import Proofs.QuicOnAckARM64TestPeer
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

def resetPTOLog (b : Buffers) : List Event :=
  [⟨b.entry+820,4,[(.write,b.connection+2296,8)]⟩]

theorem resetPTOScope (e : Loaded l a) : Scoped os.profile a.b (resetPTOLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 820)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.connection+2296,8)) (.inl (g.connHit (d := 2296) (by decide) (by decide))))) ?_
  exact .empty


theorem resetPTO (e : Loaded l a) (h : Late a q u s 820) :
    ∃ t, Path engine os.profile a.b (resetPTOLog a.b) s t ∧
      Late a q (written u (a.b.connection+2296) 0) t 824 := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2296) (n := 8) (by decide) (by decide)
  let u0 := s
  have p0 : u0.pc = a.b.entry+820 := act.pc
  have r0 := at_inst820 (s := u0) e act.frame act.live p0 (act.frame.write e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst820 u0
  change Path engine os.profile a.b [⟨a.b.entry+820,4,[(.write,reg s 19+2296,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+824 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u1) (w := 0) (.inl hit) (by
    change s.mem.write64 (reg s 19+2296) 0 = _
    rw [act.connection];rfl)
  exact ⟨u1,r0,⟨frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank.update g hit mem⟩

end Quic.OnAck.ARM64
