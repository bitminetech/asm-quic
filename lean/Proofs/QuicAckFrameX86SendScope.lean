import Proofs.QuicAckFrameX86Send

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
variable {dst : Address}

theorem sendScope (e : Loaded l a) (k : Fin 6) : Scoped os.profile a.b (sendLog os.profile a.b k) := by
  have g := e.geometry
  have max : putBegin k ≤ 526 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  unfold sendLog
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr g.valueCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr g.capCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr g.cursorCell.write)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (g.x86Return sz).1.write)))) ?_
  exact Scoped.empty

end Quic.AckFrame.X86_64
