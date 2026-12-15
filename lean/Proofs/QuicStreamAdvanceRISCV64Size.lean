import Proofs.QuicStreamAdvanceChunk
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Inspect
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

def sizeTrace (p : Buffers) (k off : Nat) : List Event :=
  [event p 78 [(.read,slot p 0,8)],
   event p 80,
   event p 84 [(.read,chunkPtr p off + 8,8)],
   event p 88 [(.read,streamAddress p k + 88,8)],
   event p 92,
   event p 94 [(.read,streamAddress p k + 112,8)]]

theorem sizeTraceSafe (g : Geometry .linuxRV p) {k off : Nat} (room : off+16 ≤ p.extent) (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ sizeTrace p k off, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [sizeTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 78 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stackFit g (d := 0) (by decide)).1)
  · apply siteBound g 80 (by decide)
    simp
  · apply siteBound g 84 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (chunkInside g room)
  · apply siteBound g 88 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 88 8 (by decide) (by decide))
  · apply siteBound g 92 (by decide)
    simp
  · apply siteBound g 94 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))

theorem readChunk (e : Loaded l a) (view : View (buffers a) (arena a s) m)
    {off : Nat} (room : off+16 ≤ (buffers a).extent) :
    mappedBytes (mapping a s) (chunkPtr (buffers a) off + 8) 8 =
      BitVec.ofNat 64 (chunkSize m off) := by
  have fit : off+8+8 ≤ (buffers a).extent := room
  rw [show chunkPtr (buffers a) off + 8 = chunkPtr (buffers a) (off+8) from field _ _ 8,
    chunkSize,← view.le fit]
  change mappedBytes (mapping a s) (ptr (buffers a) (off+8)) 8 = _
  rw [mappedWord (stateFit e.geometry fit).2.2 (rfl : bytes a s = bytes a s)]
  exact stateWord e.geometry _ fit

end Quic.StreamAdvance.RISCV64
