import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64CountRead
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

def countTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 20,4,[(.read,frame p + 24,8)]⟩,
   ⟨pcAt p 24,4,[(.read,streamAddress p k + 200,1)]⟩,
   ⟨pcAt p 28,4,[]⟩]

theorem countTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ countTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [countTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 20 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stack_inside g (off := 24) (by decide) (by decide)))
  · apply siteBound g 24 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 200 1 (by decide) (by decide))
  · apply siteBound g 28 (by decide)
    simp

end Quic.StreamAdvance.ARM64
