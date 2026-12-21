import Proofs.QuicOnAckARM64TimerPublic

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

def prepareTimerLog (b : Buffers) : List Event :=
  [⟨b.entry+824,4,[]⟩,
   ⟨b.entry+828,4,[]⟩]

theorem prepareTimerScope (e : Loaded l a) : Scoped os.profile a.b (prepareTimerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 824)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 828)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem prepareTimer (e : Loaded l a)
    (h : Late a q m s 824) :
    ∃ t, Path engine os.profile a.b (prepareTimerLog a.b) s t ∧
      Late a q m t 832 ∧ reg t 0 = a.b.connection ∧ reg t 1 = a.b.clock := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+824 := act.pc
  have r0 := at_inst824 (s := u0) e act.frame act.live p0
  let u1 := inst824 u0
  change Path engine os.profile a.b [⟨a.b.entry+824,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+828 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst828 (s := u1) e act.frame act.live p1
  let u2 := inst828 u1
  change Path engine os.profile a.b [⟨a.b.entry+828,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+832 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,.append r0 r1,⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank⟩,act.connection,?_⟩
  change reg s 27+208 = _
  rw [act.arena];rfl

end Quic.OnAck.ARM64
