import Proofs.QuicFramesOutLength
import Proofs.QuicFramesOutReadWord

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid)

def lengthArea (p : Profile) (b : Buffers) : Region := ⟨scratchAt p b 8,8⟩

def LengthPair (p : Profile) (b : Buffers) (q : Quic.FramesOut.State) (m : Bytes) :=
  [m (scratchAt p b 8).toNat,m (scratchAt p b 8 + 1).toNat] = lengthBytes b q

structure LengthEffect (p : Profile) (b : Buffers) (q : Quic.FramesOut.State) (m t : Bytes) : Prop where
  pair : LengthPair p b q t
  kept : ∀ v : Address, ¬ (lengthArea p b).Contains v → t v.toNat = m v.toNat

variable {p : Profile} {b : Buffers} {q : Quic.FramesOut.State} {m t u : Bytes}
    {slots : List (Nat × Address)}

theorem lengthMiss (g : Geometry p b) (v : Address) (miss : ¬ (lengthArea p b).Contains v) :
    v ≠ scratchAt p b 8 ∧ v ≠ scratchAt p b 8 + 1 := by
  have hit (i : Nat) (hi : i < 8) :
      (lengthArea p b).Contains (scratchAt p b 8 + BitVec.ofNat 64 i) :=
    offset_in (lengthValid g) (includes (Nat.le_refl 8)) hi
  exact ⟨fun eq => miss (eq.symm ▸ (by simpa using hit 0 (by decide) :
    (lengthArea p b).Contains (scratchAt p b 8))),fun eq => miss (eq.symm ▸ hit 1 (by decide))⟩

theorem LengthEffect.install (out : LengthEffect p b q t u)
    (g : Geometry p b) (bank : Installed p b m t slots)
    (fresh : ∀ d ∈ slots.map Prod.fst,
      sharedOffset p + 16 ≤ d ∨ d+8 ≤ sharedOffset p + 8) :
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
    g.sharedNat (i := 8) (by decide)] at hv hit
  omega

end Quic.FramesOut.Registered
