import Proofs.QuicTPWriteX86Send

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

theorem sendScope (e : Loaded l a) (k : Fin 6) : Scoped os.profile a.b (sendLog os.profile a.b k) := by
  unfold sendLog
  have g := e.geometry
  have bound : putBegin k ≤ 492 := by
    rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have span : (a.b.code os.profile).size = 620 := by cases os <;> rfl
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (g.workFit (by decide) (by decide) (by decide)).1)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (g.workFit (by decide) (by decide) (by decide)).1)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (g.workFit (by decide) (by decide) (by decide)).1)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inr (g.x86Return sz).1.write)))) ?_
  exact Scoped.empty

def IntegerTrace (a : Invocation os) (k : Fin 6) (key v : EthLib.Networking.Quic.Varint)
    (off : Nat) (es : List (Observation CallLog)) : Prop :=
  ∃ fs, FieldTrace a k key v off fs ∧ es = (sendLog os.profile a.b k).map Observation.step ++ fs

variable {es fs : List (Observation CallLog)}

theorem IntegerTrace.public (e : Loaded l a) {b : Invocation os} {l' : Load os.profile}
    (f : Loaded l' b) (same : a.b = b.b)
    (h : IntegerTrace a k key v off es) (d : IntegerTrace b k key v off fs) : es = fs := by
  obtain ⟨xs,r,rfl⟩ := h
  obtain ⟨ys,q,rfl⟩ := d
  rw [r.public e f same q,same]

theorem IntegerTrace.limit (h : IntegerTrace a k key v off es) :
    cost charge es ≤ 335 + 1 * (TPInt.encode key v).length := by
  obtain ⟨xs,r,rfl⟩ := h
  have add (ys : List (Observation CallLog)) :
      cost charge (ys ++ xs) = cost charge ys + cost charge xs := by
    simp only [cost,List.map_append,List.sum_append]
  rw [add,costSteps,show (sendLog os.profile a.b k).length = 8 by rfl]
  have := r.limit
  omega

end Quic.TPWrite.X86_64
