import Proofs.QuicTPReadTokenWords

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m s t : Bytes} {cur last : Address}
    {wire v : Wire} {q : Pending} {slots : List (Nat × Address)} {i : Nat}

def TokenPrefix (p : Profile) (b : Buffers) (s : Bytes) (v : Wire) (i : Nat) : Prop :=
  ∀ j, ∀ h : j < v.length, j < i → s (relativeAddress (tokenBase p b) j).toNat = v[j]

theorem Geometry.tokenByte (g : Geometry p b) (hi : i < 16) :
    (Region.mk (tokenBase p b) 16).Contains (relativeAddress (tokenBase p b) i) ∧
    inside (b.scratch p) (relativeAddress (tokenBase p b) i) 1 ∧
    (relativeAddress (tokenBase p b) i).toNat = (tokenBase p b).toNat + i := by
  have pos : (relativeAddress (tokenBase p b) i).toNat = (tokenBase p b).toNat + i :=
    offset_nat (subvalid g.scratch g.tokenWritable) (d := i) (w := 1) hi (by decide)
  have hit := g.tokenWritable
  refine ⟨?_,?_,pos⟩ <;> simp only [Region.Contains,inside] at hit ⊢ <;> omega

theorem LoopMemory.tokenByte (h : LoopMemory p b m s cur wire q slots)
    (g : Geometry p b) (fresh : 2 ∉ q.seen) (apart : TokenFree p slots)
    (size : v.length = 16) (hi : i < v.length) (pre : TokenPrefix p b s v i)
    (store : ∀ x : Address, t x.toNat =
      if x = relativeAddress (tokenBase p b) i then v[i] else s x.toNat) :
    LoopMemory p b m t cur wire q slots ∧ TokenPrefix p b t v (i+1) ∧ TokenChange p b s t := by
  obtain ⟨hit,_,pos⟩ := g.tokenByte (i := i) (by omega)
  have change : TokenChange p b s t := by
    intro x away
    have miss : x ≠ relativeAddress (tokenBase p b) i := fun eq => away (eq.symm ▸ hit)
    rw [store,if_neg miss]
  have tmp := h.installToken g fresh apart change rfl
  refine ⟨⟨h.tracked,tmp.words,?_,h.unread⟩,?_,change⟩
  · intro bs eq
    exact False.elim (fresh (h.tracked.token.mp (by rw [eq];rfl)))
  · intro j hj early
    rw [store]
    by_cases same : j = i
    · subst j;rw [if_pos rfl]
    · have ne : relativeAddress (tokenBase p b) j ≠ relativeAddress (tokenBase p b) i := by
        intro eq
        have earlier := (g.tokenByte (i := j) (by omega)).2.2
        rw [eq] at earlier
        omega
      rw [if_neg ne,pre j hj (by omega)]

theorem TokenPrefix.finish (pre : TokenPrefix p b s v 16) (g : Geometry p b)
    (size : v.length = 16) : tokenValue p b s = v := by
  apply tokenReadback g size
  intro i hi
  exact congrArg UInt8.toBitVec (pre i hi (by omega))

theorem LoopMemory.tokenDone (h : LoopMemory p b m s cur wire q slots)
    (g : Geometry p b) (fresh : 2 ∉ q.seen) (size : v.length = 16)
    (pre : TokenPrefix p b s v 16) :
    LoopMemory p b m s cur wire (tokenState q v) slots := by
  have snap := h.tokenSnapshot fresh
  rw [pre.finish g size] at snap
  exact snap

end Quic.TPRead.Registered
