import Proofs.QuicOnAckARM64MarkRow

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

def nextRowLog (b : Buffers) : List Event :=
  [⟨b.entry+308,4,[]⟩,
   ⟨b.entry+312,4,[]⟩,
   ⟨b.entry+316,4,[]⟩]

theorem nextRowScope (e : Loaded l a) : Scoped os.profile a.b (nextRowLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem nextRow (e : Loaded l a) (h : Walking a q k m u z v n s 308) :
    ∃ t, Path engine os.profile a.b (nextRowLog a.b) s t ∧
      Walking a q k m u z (v+24) (n-1) t 196 := by
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+308 := act.pc
  have r0 := at_inst308 (s := u0) e act.frame act.live p0
  let u1 := inst308 u0
  change Path engine os.profile a.b [⟨a.b.entry+308,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+312 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst312 (s := u1) e act.frame act.live p1
  let u2 := inst312 u1
  change Path engine os.profile a.b [⟨a.b.entry+312,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+316 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst316 (s := u2) e act.frame act.live p2
  have tgt : u2.pc+(-120) = a.b.entry+196 := by
    rw [p2];simp only [BitVec.add_assoc];rfl
  unfold inst316 at r2
  rw [tgt] at r2
  let t := {u2 with pc := a.b.entry+196}
  change Path engine os.profile a.b [⟨a.b.entry+316,4,[]⟩] u2 t at r2
  refine ⟨t,r0.append (r1.append r2),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,?_,?_⟩
  · change reg s 9+24 = _
    rw [h.ptr]
  · change reg s 10-1 = _
    rw [h.left]

end Quic.OnAck.ARM64
