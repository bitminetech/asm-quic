import Proofs.QuicOnAckARM64Stamp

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

def foundBitLog (b : Buffers) : List Event :=
  [⟨b.entry+272,4,[]⟩]

theorem foundBitScope (e : Loaded l a) : Scoped os.profile a.b (foundBitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem foundBit (e : Loaded l a) (h : Covered a q k m u z v n row s 272) :
    ∃ t, Path engine os.profile a.b (foundBitLog a.b) s t ∧
      Covered a q k m u (z.add 1) v n row t 276 := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+272 := act.pc
  have r0 := at_inst272 (s := u0) e act.frame act.live p0
  let u1 := inst272 u0
  change Path engine os.profile a.b [⟨a.b.entry+272,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+276 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u1,r0,⟨⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.walk.sweep.bank,?_,h.walk.sweep.selected⟩,h.walk.ptr,h.walk.left⟩,h.number,h.info⟩
  change reg s 25 ||| 1 = _
  rw [h.walk.sweep.batch];rfl

def stampBitLog (b : Buffers) : List Event :=
  [⟨b.entry+288,4,[]⟩]

theorem stampBitScope (e : Loaded l a) : Scoped os.profile a.b (stampBitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 288)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stampBit (e : Loaded l a) (h : Covered a q k m u z v n row s 288) :
    ∃ t, Path engine os.profile a.b (stampBitLog a.b) s t ∧
      Covered a q k m u (z.add 4) v n row t 292 := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+288 := act.pc
  have r0 := at_inst288 (s := u0) e act.frame act.live p0
  let u1 := inst288 u0
  change Path engine os.profile a.b [⟨a.b.entry+288,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+292 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u1,r0,⟨⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.walk.sweep.bank,?_,h.walk.sweep.selected⟩,h.walk.ptr,h.walk.left⟩,h.number,h.info⟩
  change reg s 25 ||| 4 = _
  rw [h.walk.sweep.batch];rfl

end Quic.OnAck.ARM64
