import Proofs.QuicAckFrameX86Branch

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


variable {i off n : Nat}
open Quic.Put24.Contract (Profile)

theorem enterScope (e : Loaded l a) (k : Fin 6) :
    Scoped os.profile a.b (enterLog os.profile a.b k) := by
  unfold enterLog
  have g := e.geometry
  have max : putBegin k ≤ 526 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (.inr g.cursorCell.read))))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (.inr g.outCell.read))))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  exact Scoped.empty

theorem finishScope (e : Loaded l a) (k : Fin 6) :
    Scoped os.profile a.b (finishLog a.b k) := by
  unfold finishLog
  have g := e.geometry
  have max : putBegin k ≤ 526 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  exact Scoped.empty

theorem walkStepScope (e : Loaded l a) (k : Fin 6) (hi : i < 8) (fit : off + i < 1184) :
    Scoped os.profile a.b (walkStep os.profile a.b k off i) := by
  unfold walkStep
  have g := e.geometry
  have max : putBegin k ≤ 526 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 628 := by cases os <;> rfl
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  have src := g.sourceByte hi
  have dst := g.packetByte fit

  have pair : ∀ op ∈ [(.read,source os.profile a.b i,1),(.write,dest a.b (off + i),1)],
      Allowed os.profile a.b op := by
    intro op hit
    rcases List.mem_cons.mp hit with rfl|last
    · exact .inr (.inr (.inr ⟨src.1,src.2⟩))
    · obtain rfl := List.mem_singleton.mp last
      exact .inr (.inl ⟨dst.1,dst.2⟩)
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) pair) ?_
  exact Scoped.empty

theorem walkScope (e : Loaded l a) (k : Fin 6) (hi : i + n ≤ 8) (fit : off + (i + n) ≤ 1184) :
    Scoped os.profile a.b (walkLog os.profile a.b k off i n) := by
  induction n generalizing i with
  | zero =>
    rw [walkLog]
    have g := e.geometry
    have max : putBegin k ≤ 526 := by
      rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have span : (a.b.code os.profile).size = 628 := by cases os <;> rfl
    have sz : os.profile.stack = 8 := by cases os <;> rfl
    refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
    exact Scoped.empty
  | succ n ih =>
    rw [walkLog]
    exact (walkStepScope e k (by omega) (by omega)).append (ih (by omega) (by omega))

theorem copyScope (e : Loaded l a) (k : Fin 6) (hi : n ≤ 8) (fit : off + n ≤ 1184) :
    Scoped os.profile a.b (copyLog os.profile a.b k off n) := by
  unfold copyLog
  apply (enterScope e k).append
  exact walkScope e k (by omega) (by omega)

end Quic.AckFrame.X86_64
