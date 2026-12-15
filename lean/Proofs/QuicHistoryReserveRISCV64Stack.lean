import Proofs.QuicHistoryReserveSpill
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Publish
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open HeapAlloc.RISCV64 (patch)
variable {data : Bytes} {j : Nat}

def spill (c : Call) (s : RAMMachine) (j : Nat) (x : Address) :=
  patch s (c.g.physical (slot c.g.d.b .linuxRV j)) 8 x

theorem spillSafe (c : Call) (f : ScratchSlot .linuxRV j) :
    canWrite c.g.d.b (slot c.g.d.b .linuxRV j) 8 := by
  exact ⟨.inr rfl,f.even c.g.d,.inr (f.within c.g.d)⟩

theorem spillView (c : Call) (s : RAMMachine) (f : ScratchSlot .linuxRV j) (x : Address) :
    mappedBytesView c.g.physical (spill c s j x) = Registered.put (mappedBytesView c.g.physical s) (slot c.g.d.b .linuxRV j) x.toNat :=
  putView c s _ _ (f.top c.g.d) (spillSafe c f)

theorem spillRead (c : Call) (s : RAMMachine) (f : ScratchSlot .linuxRV j) (x : Address) :
    readLE (mappedBytesView c.g.physical (spill c s j x)) (slot c.g.d.b .linuxRV j).toNat 8 = x.toNat := by
  rw [spillView c s f]
  exact putRead x.isLt

theorem Ready.spilled (h : Ready c data s) (f : ScratchSlot .linuxRV j) (x : Address) :
    Ready c data (spill c s j x) := by
  have view : View c data 13 (spill c s j x) := by
    unfold View
    rw [spillView c s f]
    apply h.view.spill f.fit
    exact fun i hi => f.apart i (Nat.lt_of_lt_of_le hi h.view.bound)
  have control := patchControl c s (slot c.g.d.b .linuxRV j) x (spillSafe c f)
  exact ⟨view,h.stable.extend (restrictFrame control),h.frame.extend control,h.sp⟩

theorem freeLink (c : Call) :
    Offset c.g.d.b.entry 308 + (-64068) = c.g.d.b.release ∧
      HeapFree.Registered.returnPC c.g.d.freeLoad = Offset c.g.d.b.entry 312 :=
  freePosition (d := c.g.d) c.loaded.entry.loaded (by decide +kernel)
    (by decide +kernel) (by decide)

theorem allocLink (c : Call) :
    Offset c.g.d.b.entry 206 + (-64206) = c.g.d.b.allocator ∧
      HeapAlloc.Registered.returnPC c.g.d.allocLoad = Offset c.g.d.b.entry 210 :=
  allocPosition (d := c.g.d) c.loaded.entry.loaded (by decide +kernel)
    (by decide +kernel) (by decide)

end Quic.HistoryReserve.RVBody
