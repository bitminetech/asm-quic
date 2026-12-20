import Proofs.QuicStreamOutDeleteLoss

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (inside_offset)

variable {p : Profile} {b : Buffers} {orig m s t : Bytes} {q : State}
    {slots : List (Nat × Address)} {i n : Nat} {v : Address}

def Removed (b : Buffers) (s t : Bytes) :=
  ∀ v : Address, t v.toNat = removeBytes b s v.toNat

theorem Geometry.lossArea (g : Geometry p b) :
    inside b.state (listBase b) 72 :=
  subinside g.streamRange (inside_offset g.slot (d := 128)
    (by change 128+72 ≤ 352;decide) (by decide))

theorem Geometry.lossValid (g : Geometry p b) :
    (listBase b).toNat+72 ≤ 2^64 := subvalid g.state g.lossArea

theorem Geometry.lossHit (g : Geometry p b)
    (left : (listBase b).toNat ≤ v.toNat) (right : v.toNat < (listBase b).toNat+72) :
    b.state.Contains v :=
  submem g.lossArea ⟨left,right⟩

theorem Installed.lossCount (bank : Installed p b m s slots) (g : Geometry p b)
    (h : LossImage b (wordAt m) q.losses) :
    (s (listBase b).toNat).toNat = q.losses.count := by
  rw [bank.state g (g.lossHit (Nat.le_refl _) (by omega))]
  exact h.bytes

theorem Installed.shift (bank : Installed p b m s slots) (g : Geometry p b)
    (hit : (listBase b).toNat ≤ i) (upper : i < (listBase b).toNat+72) :
    s i = m i := by
  have small : i < 2^64 := Nat.lt_of_lt_of_le upper g.lossValid
  have val := wordNat small
  have result := bank.state g (g.lossHit (v := BitVec.ofNat 64 i) (by rw [val];exact hit)
    (by rw [val];exact upper))
  rw [val] at result
  exact result

theorem Installed.removed (bank : Installed p b m s slots) (g : Geometry p b)
    (h : LossImage b (wordAt m) q.losses) (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4)
    (effect : Removed b s t) : Installed p b (removeBytes b m) t slots := by
  have count := bank.lossCount (q := q) g h
  refine ⟨?_,?_,bank.aligned⟩
  · intro v away
    rw [effect v,removeAt count pos fit,removeAt h.bytes pos fit]
    split
    · rfl
    split
    · next hit => exact bank.shift g (by omega) (by omega)
    · exact bank.outside _ away
  · intro d w mem
    refine (sameWord g.scratch (bank.aligned d w mem).1 ?_).trans (bank.value d w mem)
    intro v here
    have away : ¬ b.state.Contains v := fun hit =>
      (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) _ hit
        (submem (Geometry.scratchStack _ _) here)
    have out : ¬ ((listBase b).toNat ≤ v.toNat ∧ v.toNat < (listBase b).toNat+72) :=
      fun bad => away (g.lossHit bad.1 bad.2)
    rw [effect v,removeAt count pos fit,if_neg (by omega),if_neg (by omega)]

theorem Removed.post (effect : Removed b s t) (g : Geometry p b)
    (bank : Installed p b m s slots) (data : DataView p b orig m q)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    Installed p b (removeBytes b m) t slots ∧
      DataView p b orig (removeBytes b m) (deleteHead q) :=
  ⟨bank.removed (q := q) g data.losses pos fit effect,data.delete g pos fit⟩

end Quic.StreamOut.Registered
