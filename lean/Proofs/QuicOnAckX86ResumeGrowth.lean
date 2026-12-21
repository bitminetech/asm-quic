import Proofs.QuicOnAckX86ThroughGrowth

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

def resumeGrowthLog (b : Buffers) : List Event :=
  [⟨b.entry+819,2,[]⟩]

theorem resumeGrowthScope (e : Loaded l a) : Scoped os.profile a.b (resumeGrowthLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 819)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem resumeGrowth (e : Loaded l a) (h : Indexed a q k m u z n s 819) :
    ∃ t, Path engine os.profile a.b (resumeGrowthLog a.b) s t ∧ Indexed a q k m u z n t 704 := by
  have act := h.sweep.active
  have p0 : s.rip = a.b.entry+819 := act.pc
  have r0 := at_inst819 e act.frame act.live p0
  have canon : canonical (a.b.entry+704) = true :=
    (e.executable _ (e.geometry.site (d := 704) (by rw [size os];decide))).2
  have tgt : s.rip+2+(-117) = a.b.entry+704 := by
    rw [p0];simp only [BitVec.add_assoc];rfl
  unfold inst819 at r0
  erw [tgt,Cpu.setRipChecked,if_pos canon] at r0
  let t := {s with rip := a.b.entry+704}
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s t at r0
  rw [p0] at r0
  exact ⟨t,r0,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩

end Quic.OnAck.X86_64
