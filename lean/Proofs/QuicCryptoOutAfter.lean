import Proofs.QuicCryptoOutHandoff

namespace Quic.CryptoOut.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapAlloc.Registered (offset_nat offset_in outputBytes)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {m n : Bytes} {v : Address}

def AfterAllocation (p : Profile) (b : Buffers) (m n : Bytes) :=
  n = outputBytes m (b.allocBuffers p)

theorem AfterAllocation.same (h : AfterAllocation p b m n)
    (state : ¬ b.arena.Contains v) (output : ¬ (Region.mk (b.allocRequest p + 8) 8).Contains v) :
    n v.toNat = m v.toNat := by
  rw [h,outputBytes]
  exact (if_neg output).trans (if_neg state)

theorem AfterAllocation.outside (h : AfterAllocation p b m n) (g : Geometry p b)
    (away : untouched p b v) : n v.toNat = m v.toNat :=
  h.same away.1 (fun hit => away.2 (submem g.output.1 hit))

theorem AfterAllocation.stack (h : AfterAllocation p b m n) (g : Geometry p b)
    (cell : inside (b.stack p) v 8)
    (away : v.toNat + 8 ≤ (b.allocRequest p + 8).toNat ∨ (b.allocRequest p + 8).toNat + 8 ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have fit := Quic.StreamFree.Registered.subvalid g.stack cell
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) fit (w := 1) hi (by decide)
  rw [← pos]
  apply h.same
  · exact fun bad => g.stateApart (by simp) _ bad (offset_in g.stack cell hi)
  · change ¬ ((b.allocRequest p + 8).toNat ≤ _ ∧ _ < (b.allocRequest p + 8).toNat + 8)
    omega

end Quic.CryptoOut.Registered
