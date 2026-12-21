import Proofs.QuicOnAckX86ThroughGone

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

def resumeScanLog (b : Buffers) : List Event :=
  [⟨b.entry+554,5,[]⟩]

theorem resumeScanScope (e : Loaded l a) : Scoped os.profile a.b (resumeScanLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 554)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem resumeScan (e : Loaded l a) (h : Indexed a q k m u z n s 554) :
    ∃ t, Path engine os.profile a.b (resumeScanLog a.b) s t ∧ Indexed a q k m u z n t 323 := by
  have act := h.sweep.active
  have p0 : s.rip = a.b.entry+554 := act.pc
  have r0 := at_inst554 e act.frame act.live p0
  have canon : canonical (a.b.entry+323) = true :=
    (e.executable _ (e.geometry.site (d := 323) (by rw [size os];decide))).2
  have tgt : s.rip+5+(-236) = a.b.entry+323 := by
    rw [p0];simp only [BitVec.add_assoc];rfl
  unfold inst554 at r0
  erw [tgt,Cpu.setRipChecked,if_pos canon] at r0
  let t := {s with rip := a.b.entry+323}
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s t at r0
  rw [p0] at r0
  exact ⟨t,r0,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩

end Quic.OnAck.X86_64
