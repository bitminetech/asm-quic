import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86CountRead
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

def countTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 19,5,[(.read,frame p + 16,8)]⟩,
   ⟨addr p.entry 24,7,[(.read,streamAddress p k + 200,1)]⟩,
   ⟨addr p.entry 31,2,[]⟩]

theorem countTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ countTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [countTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 19 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stack_inside g (off := 16) (by decide) (by decide)))
  · apply siteBound g 24 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 200 1 (by decide) (by decide))
  · apply siteBound g 31 2 (by decide) (by decide)
    simp

end Quic.StreamAdvance.X86_64
