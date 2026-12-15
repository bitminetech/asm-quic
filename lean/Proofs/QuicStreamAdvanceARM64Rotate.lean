import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Free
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

def rotateTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 160,4,[]⟩]

theorem rotateTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ rotateTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [rotateTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 160 (by decide)
    simp

theorem rotate (e : Loaded l a) (ctl : Control a s)
    (here : Located a s 160) :
    ∃ t, Segment a d (rotateTrace (buffers a) (streamKey a)) s t ∧
      Located a t 84 ∧ Control a t ∧ bytes t.mem = bytes s.mem := by
  let p := buffers a
  have safe := rotateTraceSafe e.geometry (tableFit a)
  let t := scalar s 40
  have path : Steps p.entry p.heapEntry (rotateTrace p (streamKey a)) s t :=
    scalarStep (s := s) ⟨40,by decide⟩ (ctl.image e) ctl.live here trivial (.stop t)
  refine ⟨t,Segment.straight path safe,?_,ctl.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl⟩
  change s.pc - 76 = p.entry + 84
  rw [show s.pc = p.entry + 160 from here];bv_omega

end Quic.StreamAdvance.ARM64
