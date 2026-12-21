import Proofs.QuicOnAckARM64Advance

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

def evidenceLog (b : Buffers) : List Event :=
  [⟨b.entry+144,4,[]⟩,
   ⟨b.entry+148,4,[]⟩]

theorem evidenceScope (e : Loaded l a) : Scoped os.profile a.b (evidenceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem markEvidence (e : Loaded l a) (h : Comparing a q k m s 144) :
    ∃ t, Path engine os.profile a.b (evidenceLog a.b) s t ∧
      Staged a q k m m 8 t 160 := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+144 := act.pc
  have r0 := at_inst144 (s := u0) e act.frame act.live p0
  let u1 := inst144 u0
  change Path engine os.profile a.b [⟨a.b.entry+144,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+148 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst148 (s := u1) e act.frame act.live p1
  let u2 := inst148 u1
  change Path engine os.profile a.b [⟨a.b.entry+148,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+160 := by
    change u1.pc+12 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,?_,h.ptr,h.high⟩
  change reg s 25 ||| 8 = 8
  rw [h.batch];rfl

end Quic.OnAck.ARM64
