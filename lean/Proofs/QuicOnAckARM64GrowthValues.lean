import Proofs.QuicOnAckGrowthLink
import Proofs.QuicOnAckARM64ClearBatch
import Proofs.QuicOnAckARM64GetSlot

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

def growthValuesLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+712,4,[(.read,v+8,8)]⟩,
   ⟨b.entry+716,4,[]⟩]

theorem growthValuesScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (growthValuesLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 712)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 716)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthValues (e : Loaded l a) (h : Indexed a q k m (unmark u v row) z n s 712)
    (ptr : reg s 0 = v) (info : reg s 9 = row.info)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (growthValuesLog a.b v) s t ∧
      Indexed a q k m (unmark u v row) z n t 720 ∧
      reg t 1 = row.time ∧ reg t 2 = row.info &&& 65535 := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  have val := (h.sweep.bank.stateWord g hit).trans (data.unmarkTime g)
  let u0 := s
  have p0 : u0.pc = a.b.entry+712 := act.pc
  have r0 := at_inst712 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [ptr];exact .inl hit))
  let u1 := inst712 u0
  change Path engine os.profile a.b [⟨a.b.entry+712,4,[(.read,reg u0 0+8,8)]⟩] u0 u1 at r0
  rw [ptr] at r0
  have p1 : u1.pc = a.b.entry+716 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst716 (s := u1) e act.frame act.live p1
  let u2 := inst716 u1
  change Path engine os.profile a.b [⟨a.b.entry+716,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+720 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append r1,⟨⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩,?_,?_⟩
  · change s.mem.read64 (reg s 0+8) = _
    erw [ptr,read_word _ _ fit]
    exact val
  change reg s 9 &&& 65535 = _
  rw [info]

end Quic.OnAck.ARM64
