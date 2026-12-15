import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64CountRead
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

def countTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 14 [(.read,slot p 8,8)],
   event p 16 [(.read,streamAddress p k + 200,1)],
   event p 20]

theorem countTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ countTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [countTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 14 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stackFit g (d := 8) (by decide)).1)
  · apply siteBound g 16 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 200 1 (by decide) (by decide))
  · apply siteBound g 20 (by decide)
    simp

end Quic.StreamAdvance.RISCV64
