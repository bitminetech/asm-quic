import Proofs.QuicAckFrameRISCV64Send

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
variable {dst : Address}

theorem sendScope (e : Loaded l a) (k : Fin 6) : Scoped .linuxRV a.b (sendLog .linuxRV a.b k) := by
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold sendLog
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k)).2;omega) (fw (putBegin k)).1 (singleAccess (.inr (.inr g.valueCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 2)).2;omega) (fw (putBegin k + 2)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 4)).2;omega) (fw (putBegin k + 4)).1 (singleAccess (.inr (.inr g.capCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 6)).2;omega) (fw (putBegin k + 6)).1 (singleAccess (.inr (.inr g.cursorCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 8)).2;omega) (fw (putBegin k + 8)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 10)).2;omega) (fw (putBegin k + 10)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 12)).2;omega) (fw (putBegin k + 12)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 14)).2;omega) (fw (putBegin k + 14)).1 noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
