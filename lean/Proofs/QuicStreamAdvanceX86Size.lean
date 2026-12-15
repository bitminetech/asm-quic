import Proofs.QuicStreamAdvanceChunk
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Inspect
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

def sizeTrace (p : Buffers) (k off : Nat) : List Event :=
  [⟨addr p.entry 113,4,[(.read,frame p + 8,8)]⟩,
   ⟨addr p.entry 117,5,[(.read,chunkPtr p off + 8,8)]⟩,
   ⟨addr p.entry 122,4,[(.read,streamAddress p k + 88,8)]⟩,
   ⟨addr p.entry 126,4,[(.read,streamAddress p k + 112,8)]⟩,
   ⟨addr p.entry 130,2,[]⟩]

theorem sizeTraceSafe (g : Geometry os.profile p) {k off : Nat} (room : off+16 ≤ p.extent) (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ sizeTrace p k off, localEvent os.profile p ev := by
  intro ev mem
  simp only [sizeTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 113 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stack_inside g (off := 8) (by decide) (by decide)))
  · apply siteBound g 117 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (chunkInside g room)
  · apply siteBound g 122 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 88 8 (by decide) (by decide))
  · apply siteBound g 126 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))
  · apply siteBound g 130 2 (by decide) (by decide)
    simp

theorem readChunk (e : Loaded l a) (view : View (buffers a) (arena a s) m)
    {off : Nat} (room : off+16 ≤ (buffers a).extent) :
    s.mem.readSize .q (chunkPtr (buffers a) off + 8) =
      BitVec.ofNat 64 (chunkSize m off) := by
  have fit : off+8+8 ≤ (buffers a).extent := room
  rw [show chunkPtr (buffers a) off + 8 = chunkPtr (buffers a) (off+8) from field _ _ 8,
    chunkSize,← view.le fit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (StreamDrop.readLE_bound _ _ _)]
  exact read_arena s.mem e.geometry.stateValid fit

end Quic.StreamAdvance.X86_64
