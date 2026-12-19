import Proofs.QuicAckFrameARM64Send

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
variable {dst : Address}

theorem sendScope (e : Loaded l a) (k : Fin 6) : Scoped os.profile a.b (sendLog os.profile a.b k) := by
  have g := e.geometry
  have max : putBegin k ≤ 548 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold sendLog
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr g.valueCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr g.capCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr g.cursorCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
