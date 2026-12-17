import Proofs.QuicStreamNewRISCV64AllocPath
import Proofs.QuicAllocSlotRISCV64Baseline

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

structure Certificate (a : Invocation) (s t : RAMMachine) (p : Quic.AllocSlot.Registered.Public)
    (es : List Quic.AllocSlot.Registered.Event) : Prop where
  result : bytes a t = Quic.AllocSlot.Registered.referenceBytes (bytes a s) p
  outside : ∀ i, ¬ Quic.AllocSlot.Registered.Changed p i → bytes a t i = bytes a s i
  scope : ∀ x ∈ es, Quic.AllocSlot.Registered.permitted p Quic.AllocSlot.RISCV64.imageBytes.length 0 x
  limit : es.length ≤ 7 * p.count + 1600

theorem certificate {es : List Quic.AllocSlot.Registered.Event}
    (h : Quic.AllocSlot.RISCV64.LoadedEntry a.calls.alloc ⟨s,a.physical,a.footprint⟩)
    (steps : Quic.AllocSlot.RISCV64.Steps a.calls.alloc.actualEntry es s t)
    (pc : t.regs.get? .PC = some (Quic.AllocSlot.Registered.returnPC a.calls.alloc)) :
    Certificate a s t (Quic.AllocSlot.RISCV64.key a.calls.alloc.actualEntry ⟨s,a.physical,a.footprint⟩) es := by
  have eq : Equal (Quic.AllocSlot.Registered.requirements (Quic.AllocSlot.RISCV64.registered)) :=
    Quic.AllocSlot.RISCV64.linux_equal
  exact ⟨eq.referenceOutput a.calls.alloc ⟨s,a.physical,a.footprint⟩ es (⟨s,a.physical,a.footprint⟩,t) h ⟨rfl,steps,pc⟩,
    eq.memoryBounds.1 a.calls.alloc ⟨s,a.physical,a.footprint⟩ es (⟨s,a.physical,a.footprint⟩,t) h ⟨rfl,steps,pc⟩,
    eq.memoryBounds.2 a.calls.alloc ⟨s,a.physical,a.footprint⟩ es (⟨s,a.physical,a.footprint⟩,t) h ⟨rfl,steps,pc⟩,
    eq.terminationAndBounds.2 a.calls.alloc ⟨s,a.physical,a.footprint⟩ es (⟨s,a.physical,a.footprint⟩,t) h ⟨rfl,steps,pc⟩⟩

end Quic.StreamNew.RISCV64
