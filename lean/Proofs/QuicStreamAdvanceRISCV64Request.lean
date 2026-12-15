import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Bump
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

theorem Saved.capacity (saved : Saved a m) (geo : Geometry .linuxRV (buffers a)) (w : Address) :
    Saved a (written m (slot (buffers a) 24) w) :=
  ⟨(slotKeep geo m 24 0 (by decide) (by decide) (by decide) _).trans saved.state,
    (slotKeep geo m 24 8 (by decide) (by decide) (by decide) _).trans saved.stream,
    (slotKeep geo m 24 40 (by decide) (by decide) (by decide) _).trans saved.link⟩

def request (p : Buffers) (m : Bytes) : Bytes :=
  (written (written m (slot p 16) 0) (slot p 24) 6)

theorem requestFrame (g : Geometry .linuxRV p) (m : Bytes) :
    MemoryFrame (p.stackWrite .linuxRV).Contains m (request p m) :=
  (MemoryFrame.store _ _ _ (r := p.stackWrite .linuxRV) (stackFit g (d := 16) (by decide)).1).trans
    (MemoryFrame.store _ _ _ (r := p.stackWrite .linuxRV) (stackFit g (d := 24) (by decide)).1)

theorem requestWords (g : Geometry .linuxRV p) (m : Bytes) :
    wordAt (request p m) (slot p 16) = 0 ∧
    wordAt (request p m) (slot p 24) = 6 := by
  unfold request
  constructor
  · rw [slotKeep g _ 24 16 (by decide) (by decide) (by decide),wordWritten]
  · exact wordWritten _ _ _

theorem requestView (g : Geometry .linuxRV p) (m : Bytes) :
    View p (stateBytes (request p m) p) (stateBytes m p) :=
  (requestFrame g m).state g

theorem requestSaved (e : Loaded l a) (ctl : Control a s) :
    Saved a (request (buffers a) (bytes a s)) :=
  (ctl.saved.loan e.geometry 0).capacity e.geometry 6

end Quic.StreamAdvance.RISCV64
