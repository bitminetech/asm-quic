import Proofs.QuicOnAckARM64ThroughGone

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

variable {u : Bytes} {z : Evidence} {n : Address}

def resumeScanLog (b : Buffers) : List Event :=
  [⟨b.entry+532,4,[]⟩]

theorem resumeScanScope (e : Loaded l a) : Scoped os.profile a.b (resumeScanLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 532)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem resumeScan (e : Loaded l a) (h : Indexed a q k m u z n s 532) :
    ∃ t, Path engine os.profile a.b (resumeScanLog a.b) s t ∧ Indexed a q k m u z n t 324 := by
  have act := h.sweep.active
  have p0 : s.pc = a.b.entry+532 := act.pc
  have r0 := at_inst532 e act.frame act.live p0
  have tgt : s.pc+(-208) = a.b.entry+324 := by
    rw [p0];simp only [BitVec.add_assoc];rfl
  unfold inst532 at r0
  rw [tgt] at r0
  let t := {s with pc := a.b.entry+324}
  change Path engine os.profile a.b [⟨a.b.entry+532,4,[]⟩] s t at r0
  exact ⟨t,r0,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
    act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩

end Quic.OnAck.ARM64
