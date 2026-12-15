import Expected.QuicStreamAdvanceRISCV64Complete
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Return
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

def postTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 164,
   event p 166 [(.read,slot p 40,8)],
   event p 168,
   event p 170]

theorem postTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ postTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [postTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 164 (by decide)
    simp
  · apply siteBound g 166 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stackFit g (d := 40) (by decide)).1)
  · apply siteBound g 168 (by decide)
    simp
  · apply siteBound g 170 (by decide)
    simp

theorem returnSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k+streamBytes ≤ p.extent) :
    ∀ ev ∈ returnTrace p, localEvent .linuxRV p ev := by
  have same : returnTrace p = postTrace p k := by
    unfold returnTrace postTrace
    rfl
  rw [same]
  exact postTraceSafe g fit

theorem leave (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 164) :
    ∃ t, Segment a d (returnTrace (buffers a)) s t ∧
      t.regs.get? .PC = some (continuation l) ∧
      bytes a t = bytes a s ∧
      reg t .x10 = 0 ∧
      (registered).abi l a (a,t) := by
  have safe := returnSafe e.geometry (tableFit a)
  obtain ⟨t,run,back,mem,status,fr⟩ := return_zero e ctl.sp ctl.saved.link (locate e ctl pc)
  exact ⟨t,Segment.straight (rawPath e run) safe,back,mem,status,back,fr⟩

end Quic.StreamAdvance.RISCV64
