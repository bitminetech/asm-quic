import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Enter
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

def backTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 80,4,[]⟩]

theorem backTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ backTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [backTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 80 (by decide)
    simp

theorem back (e : Loaded l a) (srv : Services a d) (ctl : Control a s)
    (pc : s.pc = Remove.returnPC d) :
    ∃ t, Segment a d (backTrace (buffers a) (streamKey a)) s t ∧
      Located a t 20 ∧ Control a t ∧ bytes t.mem = bytes s.mem := by
  let p := buffers a
  have here : Located a s 80 := by rw [(removalAddress e srv).2] at pc;exact pc
  have safe := backTraceSafe e.geometry (tableFit a)
  let t := scalar s 20
  have path : Steps p.entry p.heapEntry (backTrace p (streamKey a)) s t :=
    scalarStep (s := s) ⟨20,by decide⟩ (ctl.image e) ctl.live here trivial (.stop t)
  refine ⟨t,Segment.straight path safe,?_,ctl.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl⟩
  change s.pc - 60 = p.entry + 20
  rw [show s.pc = p.entry + 80 from here];bv_omega

end Quic.StreamAdvance.ARM64
