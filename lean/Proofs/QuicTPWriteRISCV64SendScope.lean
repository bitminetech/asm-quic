import Proofs.QuicTPWriteRISCV64Send

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

theorem sendScope (e : Loaded l a) (k : Fin 6) : Scoped .linuxRV a.b (sendLog a.b k) := by
  unfold sendLog
  have g := e.geometry
  have bound : putBegin k ≤ 310 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code .linuxRV).size = 464 := by rfl
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k)).2;omega) (fw (putBegin k)).1 (singleAccess (.inr (.inr (g.workFit (by decide) (by decide) (by decide)).1)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 2)).2;omega) (fw (putBegin k + 2)).1 (singleAccess (.inr (.inr (g.workFit (by decide) (by decide) (by decide)).1)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 4)).2;omega) (fw (putBegin k + 4)).1 (singleAccess (.inr (.inr (g.workFit (by decide) (by decide) (by decide)).1)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 6)).2;omega) (fw (putBegin k + 6)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 8)).2;omega) (fw (putBegin k + 8)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 10)).2;omega) (fw (putBegin k + 10)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 12)).2;omega) (fw (putBegin k + 12)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (putBegin k + 14)).2;omega) (fw (putBegin k + 14)).1 noAccess) ?_
  exact Scoped.empty

def IntegerTrace (a : Invocation) (k : Fin 6) (key v : EthLib.Networking.Quic.Varint)
    (off : Nat) (es : List (Observation CallLog)) : Prop :=
  ∃ fs, FieldTrace a k key v off fs ∧ es = (sendLog a.b k).map Observation.step ++ fs

variable {es fs : List (Observation CallLog)}

theorem IntegerTrace.public (e : Loaded l a) {b : Invocation} {l' : Load .linuxRV}
    (f : Loaded l' b) (same : a.b = b.b)
    (h : IntegerTrace a k key v off es) (d : IntegerTrace b k key v off fs) : es = fs := by
  obtain ⟨xs,r,rfl⟩ := h
  obtain ⟨ys,q,rfl⟩ := d
  rw [r.public e f same q,same]

theorem IntegerTrace.limit (h : IntegerTrace a k key v off es) :
    cost charge es ≤ 653 + 6 * (TPInt.encode key v).length := by
  obtain ⟨xs,r,rfl⟩ := h
  have add (ys : List (Observation CallLog)) :
      cost charge (ys ++ xs) = cost charge ys + cost charge xs := by
    simp only [cost,List.map_append,List.sum_append]
  rw [add,costSteps,show (sendLog a.b k).length = 8 by rfl]
  have := r.limit
  omega

end Quic.TPWrite.RISCV64
