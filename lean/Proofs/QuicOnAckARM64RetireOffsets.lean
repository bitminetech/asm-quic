import Proofs.QuicOnAckARM64InspectRecord
import Proofs.QuicOnAckARM64RemoveSites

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

private theorem offset_cancel (x y : Address) : (x+y)-x = y := by
  rw [BitVec.add_comm,BitVec.add_sub_cancel]

def offsetsLog (b : Buffers) : List Event :=
  [⟨b.entry+500,4,[]⟩,
   ⟨b.entry+504,4,[]⟩]

theorem offsetsScope (e : Loaded l a) : Scoped os.profile a.b (offsetsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem offsets (e : Loaded l a) (h : Indexed a q k m u z n s 500)
    (ptr : reg s 0 = (a.b.arena+v)) :
    ∃ t, Path engine os.profile a.b (offsetsLog a.b) s t ∧
      Indexed a q k m u z n t 508 ∧ reg t 9 = (BitVec.ofNat 64 a.b.conn) ∧
      reg t 0 = v := by
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+500 := act.pc
  have r0 := at_inst500 (s := u0) e act.frame act.live p0
  let u1 := inst500 u0
  change Path engine os.profile a.b [⟨a.b.entry+500,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+504 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst504 (s := u1) e act.frame act.live p1
  let u2 := inst504 u1
  change Path engine os.profile a.b [⟨a.b.entry+504,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+508 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append (r1),⟨⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩,?_,?_⟩
  · change reg s 19-reg s 27 = _
    rw [act.connection,act.arena]
    exact offset_cancel _ _
  · change reg s 0-reg s 27 = _
    rw [ptr,act.arena,offset_cancel]

end Quic.OnAck.ARM64
