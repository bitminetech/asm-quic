import Proofs.QuicV3Baseline
import Proofs.QuicLookupBounds

namespace Quic.V3
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte disp member)
open Quic.Put24.Contract (Profile)
open Quic.Slot.Registered (Obs)
variable {p : Profile} (d : Data p)
abbrev num (n : Nat) := BitVec.ofNat 64 n

theorem slotCells {i : Nat} (ok : i < 4) :
    ∀ j < 8, d.a.result.Contains (d.a.slot i + num j) := by
  intro j hj
  unfold Args.slot atByte num
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member (r := d.a.result) (i := 8*i+j) d.output (by change _ < 32;omega)

theorem slotApart {i j : Nat} (ok : i < 4) (lt : j < i) :
    ∀ b < 8, ∀ k < 8, atByte (d.a.slot i) b ≠ atByte (d.a.slot j) k := by
  intro b hb k hk eq
  have cap := d.output
  simp only [Args.result,Region.Valid] at cap
  simp only [Args.slot,atByte,BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have x := disp (base := d.a.output) (n := 8*i+b) (by omega)
  have y := disp (base := d.a.output) (n := 8*j+k) (by omega)
  unfold atByte at x y
  rw [eq] at x
  omega

theorem slotNext (a : Args) (i : Nat) : a.slot i + 8 = a.slot (i+1) := by
  simp [Args.slot,atByte,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem pubNext {a : Args} {old fresh : Address → Address} {vs : List Address}
    {v : Address} (h : Published a old vs)
    (put : fresh (a.slot vs.length) = v)
    (kept : ∀ i < vs.length, fresh (a.slot i) = old (a.slot i)) :
    Published a fresh (vs ++ [v]) := by
  intro i hi
  by_cases lt : i < vs.length
  · rw [List.getElem_append_left lt,kept _ lt,h _ lt]
  · have eq : i = vs.length := by simp only [List.length_append,List.length_singleton] at hi;omega
    subst i
    simpa using put

theorem packetCell {i : Nat} (hi : i < d.a.stop) : ¬ d.a.result.Contains (d.a.byte i) :=
  d.disjoint d.a.bytes (by simp) _ (member d.packet hi)

def ev (a : Args) (i : Nat) : Obs := (atByte a.entry i,none,none)
def load (a : Args) (i : Nat) (v : Address) (n : Nat) : Obs := (atByte a.entry i,some (v,n),none)
def putWord (a : Args) (i j : Nat) : Obs := (atByte a.entry i,none,some (a.slot j,8))

end Quic.V3
