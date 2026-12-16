import Proofs.QuicRecordGoneARM64SpaceEvidence
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem SpaceEvidence.localWrite (ev : SpaceEvidence a s t) :
    t.mem = putLocal (buffers a) s.mem 8 (spaceWord a) := by
  have mem := ev.mem
  rw [local_output] at mem
  exact mem

structure SpaceFound (a : Invocation os) (s : State) : Prop
    extends Ledger a s 116 (afterFlight (arena a a.initial) (req a)) where
  result : getLocal (buffers a) s.mem 8 = spaceWord a

theorem SpaceEvidence.fixed (ev : SpaceEvidence a s t) (h : SpaceStart a s) :
    Fixed a t := by
  refine ⟨(congrArg State.vregs ev.ambient).trans h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
  refine Eq.trans (ev.keeps j ?_ ?_)
    (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
  all_goals intro bad;subst j;contradiction

theorem SpaceEvidence.found (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    SpaceFound a t := by
  have g := e.geometry
  have mem := ev.localWrite
  have spills := h.saved.put g 8 (by decide) (spaceWord a)
  have stack := local_frame g s.mem 8 (by decide) (spaceWord a)
  have read := local_written g s.mem 8 (by decide) (spaceWord a)
  rw [← mem] at spills stack read
  have wr := h.writes.trans (stack.weaken fun _ => Or.inr)
  have view : View (buffers a) (arena a t) (arena a s) :=
    keep_state stack g.stateValid fun _ st hit => g.stateApart _ st (stack_in hit)
  exact ⟨⟨⟨ev.live,ev.sp.trans h.sp,ev.fixed h,spills,wr⟩,ev.pc,
    (ev.keeps 27 (by decide) (by decide)).trans h.base,
    (ev.keeps 20 (by decide) (by decide)).trans h.recPtr,
    (ev.keeps 19 (by decide) (by decide)).trans h.connPtr,
    (ev.keeps 21 (by decide) (by decide)).trans h.ack,
    (ev.keeps 22 (by decide) (by decide)).trans h.detail,view.trans h.view⟩,read⟩

end Quic.RecordGone.ARM64