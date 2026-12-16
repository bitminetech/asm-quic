import Proofs.QuicRefLostARM64SpaceEvidence
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem SpaceEvidence.localWrite (ev : SpaceEvidence a s t) :
    t.mem = putLocal (buffers a) s.mem 0 (spaceWord a) := by
  have mem := ev.mem
  rw [local_arg] at mem
  exact mem

structure SpaceFound (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset .space)
  connPtr : reg s 21 = connection a
  refPtr : reg s 20 = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  result : getLocal (buffers a) s.mem 0 = spaceWord a


theorem SpaceEvidence.fixed (ev : SpaceEvidence a s t) (h : SpaceStart a s) :
    Fixed a t := by
  refine ⟨(congrArg State.vregs ev.ambient).trans h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  refine Eq.trans (ev.keeps j ?_ ?_)
    (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30)
  all_goals intro bad;subst j;contradiction

theorem SpaceEvidence.found (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    SpaceFound a t := by
  have g := e.geometry
  have mem := ev.localWrite
  have spills := h.saved.put g 0 (by decide) (spaceWord a)
  have stack := h.stack.trans (local_frame g s.mem 0 (by decide) (spaceWord a))
  have read := local_written g s.mem 0 (by decide) (spaceWord a)
  rw [← mem] at spills stack read
  have wr := stack.weaken (more := mutable os.profile (buffers a)) fun _ => Or.inr
  refine ⟨⟨ev.live,ev.sp.trans h.sp,ev.fixed h,spills,wr⟩,ev.pc,?_,?_,stack,read⟩
  · exact (ev.keeps 21 (by decide) (by decide)).trans h.connPtr
  · exact (ev.keeps 20 (by decide) (by decide)).trans h.refPtr

end Quic.RefLost.ARM64
