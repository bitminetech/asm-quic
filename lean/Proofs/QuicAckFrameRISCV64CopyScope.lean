import Proofs.QuicAckFrameRISCV64Branch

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


variable {i off n : Nat}
open Quic.Put24.Contract (Profile)

theorem enterScope (e : Loaded l a) (k : Fin 6) :
    Scoped .linuxRV a.b (enterLog a.b k) := by
  unfold enterLog
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 18)).2;omega) (fw (putBegin k + 18)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 22)).2;omega) (fw (putBegin k + 22)).1 (singleAccess (.inr (.inr (.inr g.cursorCell.read))))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 24)).2;omega) (fw (putBegin k + 24)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 26)).2;omega) (fw (putBegin k + 26)).1 (singleAccess (.inr (.inr (.inr g.outCell.read))))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 28)).2;omega) (fw (putBegin k + 28)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 32)).2;omega) (fw (putBegin k + 32)).1 noAccess) ?_
  exact Scoped.empty

theorem walkStepScope (e : Loaded l a) (k : Fin 6) (hi : i < 8) (fit : off + i < 1184) :
    Scoped .linuxRV a.b (walkStep .linuxRV a.b k off i) := by
  unfold walkStep
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have src := g.sourceByte hi
  have dst := g.packetByte fit
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 54)).2;omega) (fw (putBegin k + 54)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 56)).2;omega) (fw (putBegin k + 56)).1 (singleAccess (.inr (.inr (.inr ⟨src.1,src.2⟩))))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 60)).2;omega) (fw (putBegin k + 60)).1 (singleAccess (.inr (.inl ⟨dst.1,dst.2⟩)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 64)).2;omega) (fw (putBegin k + 64)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 66)).2;omega) (fw (putBegin k + 66)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 68)).2;omega) (fw (putBegin k + 68)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 70)).2;omega) (fw (putBegin k + 70)).1 noAccess) ?_
  exact Scoped.empty

theorem walkScope (e : Loaded l a) (k : Fin 6) (hi : i + n ≤ 8) (fit : off + (i + n) ≤ 1184) :
    Scoped .linuxRV a.b (walkLog .linuxRV a.b k off i n) := by
  induction n generalizing i with
  | zero =>
    rw [walkLog]
    have g := e.geometry
    have max : putBegin k ≤ 534 := by
      rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have span : (a.b.code .linuxRV).size = 648 := by rfl

    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 54)).2;omega) (fw (putBegin k + 54)).1 noAccess) ?_
    exact Scoped.empty
  | succ n ih =>
    rw [walkLog]
    exact (walkStepScope e k (by omega) (by omega)).append (ih (by omega) (by omega))

theorem alignedScope (e : Loaded l a) (k : Fin 6) :
    Scoped .linuxRV a.b (alignedLog a.b k) := by
  unfold alignedLog
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 34)).2;omega) (fw (putBegin k + 34)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 36)).2;omega) (fw (putBegin k + 36)).1 noAccess) ?_
  exact Scoped.empty

theorem unalignedScope (e : Loaded l a) (k : Fin 6) :
    Scoped .linuxRV a.b (unalignedLog a.b k) := by
  unfold unalignedLog
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 34)).2;omega) (fw (putBegin k + 34)).1 noAccess) ?_
  exact Scoped.empty

theorem wordAdvanceScope (e : Loaded l a) (k : Fin 6) :
    Scoped .linuxRV a.b (wordAdvanceLog a.b k) := by
  unfold wordAdvanceLog
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 46)).2;omega) (fw (putBegin k + 46)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 48)).2;omega) (fw (putBegin k + 48)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 50)).2;omega) (fw (putBegin k + 50)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 52)).2;omega) (fw (putBegin k + 52)).1 noAccess) ?_
  exact Scoped.empty

theorem checkScope (e : Loaded l a) (k : Fin 6) :
    Scoped .linuxRV a.b (checkLog a.b k) := by
  unfold checkLog
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 38)).2;omega) (fw (putBegin k + 38)).1 noAccess) ?_
  exact Scoped.empty

theorem wideScope (e : Loaded l a) (k : Fin 6) (fit : off + 8 ≤ 1184) :
    Scoped .linuxRV a.b (wideLog a.b k off) := by
  unfold wideLog
  have g := e.geometry
  have max : putBegin k ≤ 534 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have ptr : inside a.b.arena (dest a.b off) 8 := by
    change a.b.state.toNat ≤ (dest a.b off).toNat ∧ (dest a.b off).toNat + 8 ≤ a.b.state.toNat + 1184
    rw [g.destNat (by omega)]
    omega
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 42)).2;omega) (fw (putBegin k + 42)).1 (singleAccess (.inr (.inr (.inr g.wireCell.read))))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 44)).2;omega) (fw (putBegin k + 44)).1 (singleAccess (.inr (.inl ptr)))) ?_
  exact Scoped.empty

theorem chooseScope (e : Loaded l a) (k : Fin 6) (hi : n ≤ 8) (fit : off + n ≤ 1184) :
    Scoped .linuxRV a.b (chooseLog a.b k off n) := by
  unfold chooseLog
  split
  next eq =>
    subst n
    unfold fullLog
    exact ((((checkScope e k).append (wideScope e k fit)).append (wordAdvanceScope e k)).append
      (checkScope e k)).append (walkScope e k (by decide) fit)
  next =>
    exact (checkScope e k).append (walkScope e k (by omega) (by omega))

theorem copyScope (e : Loaded l a) (k : Fin 6) (hi : n ≤ 8) (fit : off + n ≤ 1184) :
    Scoped .linuxRV a.b (copyLog a.b k off n) := by
  unfold copyLog
  apply (enterScope e k).append
  split
  · exact (alignedScope e k).append (chooseScope e k hi fit)
  · exact (unalignedScope e k).append (walkScope e k (by omega) (by omega))

end Quic.AckFrame.RISCV64
