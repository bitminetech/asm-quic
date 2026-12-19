import Proofs.QuicAckFrameARM64Branch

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


variable {i off n : Nat}
open Quic.Put24.Contract (Profile)

theorem enterScope (e : Loaded l a) (k : Fin 6) :
    Scoped os.profile a.b (enterLog os.profile a.b k) := by
  unfold enterLog
  have g := e.geometry
  have max : putBegin k ≤ 548 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (.inr g.cursorCell.read))))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (.inr g.outCell.read))))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  exact Scoped.empty

theorem walkStepScope (e : Loaded l a) (k : Fin 6) (hi : i < 8) (fit : off + i < 1184) :
    Scoped os.profile a.b (walkStep os.profile a.b k off i) := by
  unfold walkStep
  have g := e.geometry
  have max : putBegin k ≤ 548 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  have src := g.sourceByte hi
  have dst := g.packetByte fit
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (.inr ⟨src.1,src.2⟩))))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inl ⟨dst.1,dst.2⟩)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  exact Scoped.empty

theorem walkScope (e : Loaded l a) (k : Fin 6) (hi : i + n ≤ 8) (fit : off + (i + n) ≤ 1184) :
    Scoped os.profile a.b (walkLog os.profile a.b k off i n) := by
  induction n generalizing i with
  | zero =>
    rw [walkLog]
    exact Scoped.empty
  | succ n ih =>
    rw [walkLog]
    exact (walkStepScope e k (by omega) (by omega)).append (ih (by omega) (by omega))

theorem copyScope (e : Loaded l a) (k : Fin 6) (hi : n ≤ 8) (fit : off + n ≤ 1184) :
    Scoped os.profile a.b (copyLog os.profile a.b k off n) := by
  unfold copyLog
  apply (enterScope e k).append
  exact walkScope e k (by omega) (by omega)

end Quic.AckFrame.ARM64
