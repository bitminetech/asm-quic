import Proofs.QuicRefLostARM64Locals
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




structure Found (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset .find)
  base : reg s 19 = (buffers a).state
  refPtr : reg s 20 = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  result : getLocal (buffers a) s.mem 0 = answer a


theorem FindEvidence.fixed (ev : FindEvidence a s t) (h : FindStart a s) :
    Fixed a t := by
  refine ⟨(congrArg State.vregs ev.ambient).trans h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  refine Eq.trans (ev.keeps j ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30)
  all_goals intro bad;subst j;contradiction

theorem FindEvidence.mask (ev : FindEvidence a s t) {mask : Address} (held : reg s 22 = mask) :
    reg t 22 = mask := by
  exact (ev.keeps 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans held

theorem FindEvidence.found (ev : FindEvidence a s t) (e : Loaded l a) (h : FindStart a s) :
    Found a t := by
  have g := e.geometry
  have mem := ev.localWrite
  have spills := h.saved.put g 0 (by decide) (answer a)
  have stack := h.stack.trans (local_frame g s.mem 0 (by decide) (answer a))
  have read := local_written g s.mem 0 (by decide) (answer a)
  rw [← mem] at spills stack read
  have wr := stack.weaken (more := mutable os.profile (buffers a)) fun _ => Or.inr
  refine ⟨⟨ev.live,ev.sp.trans h.sp,ev.fixed h,spills,wr⟩,ev.pc,?_,?_,stack,read⟩
  · exact (ev.keeps 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
  · exact (ev.keeps 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.refPtr

end Quic.RefLost.ARM64
