import Proofs.QuicStreamFrameLength
import Proofs.QuicStreamFrameServed

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid)

def lengthArea (p : Profile) (b : Buffers) : Region := ⟨localPtr p b 48,8⟩

def LengthPair (p : Profile) (b : Buffers) (fit : representable b.q) (m : Bytes) :=
  [m (localPtr p b 48).toNat,m (localPtr p b 48 + 1).toNat] = lengthBytes b.q fit

structure LengthEffect (p : Profile) (b : Buffers) (fit : representable b.q) (m t : Bytes) : Prop where
  pair : LengthPair p b fit t
  kept : ∀ v : Address, ¬ (lengthArea p b).Contains v → t v.toNat = m v.toNat

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m t u : Bytes}
    {slots : List (Nat × Address)}

theorem lengthMiss (g : Geometry p b) (v : Address) (miss : ¬ (lengthArea p b).Contains v) :
    v ≠ localPtr p b 48 ∧ v ≠ localPtr p b 48 + 1 := by
  have hit (i : Nat) (hi : i < 8) :
      (lengthArea p b).Contains (localPtr p b 48 + BitVec.ofNat 64 i) :=
    offset_in (lengthValid g) (includes (Nat.le_refl 8)) hi
  exact ⟨fun eq => miss (eq.symm ▸ (by simpa using hit 0 (by decide) :
    (lengthArea p b).Contains (localPtr p b 48))),fun eq => miss (eq.symm ▸ hit 1 (by decide))⟩

theorem LengthEffect.field (out : LengthEffect p b fit t u) (g : Geometry p b) {j : Field}
    (earlier : Encoded p b fit j t) : Encoded p b fit j u := by
  apply earlier.preserve g
  intro v live
  apply out.kept
  intro hit
  simp only [Region.Contains,Field.area,Field.outNat _ g,lengthArea,
    localNat g (d := 48) (n := 8) (by decide) (by decide)] at live hit
  cases j <;> simp only [Field.index] at live <;> omega

theorem LengthEffect.install (out : LengthEffect p b fit t u)
    (g : Geometry p b) (bank : Installed p b m t slots)
    (fresh : ∀ d ∈ slots.map Prod.fst,
      bodyStart p + 56 ≤ d ∨ d+8 ≤ bodyStart p + 48) :
    Installed p b m u slots := by
  refine ⟨fun v away => (out.kept v (fun hit => away (submem (lengthOutput g) hit))).trans
    (bank.outside v away),?_,bank.aligned⟩
  intro d w live
  obtain ⟨pos,eq,_⟩ := bank.aligned d w live
  refine Eq.trans ?_ (bank.value d w live)
  apply sameWord (r := ⟨cell p b d,8⟩) (subvalid g.scratch pos) (includes (Nat.le_refl 8))
  intro v hv
  apply out.kept
  intro hit
  have := fresh d (List.mem_map_of_mem live)
  simp only [Region.Contains,lengthArea,eq,
    localNat g (d := 48) (n := 8) (by decide) (by decide)] at hv hit
  omega

end Quic.StreamFrame.Registered
