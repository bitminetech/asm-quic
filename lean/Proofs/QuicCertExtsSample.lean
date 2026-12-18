import Proofs.QuicCertExtsInvariant

namespace Quic.CertExts.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

def inputAt (b : Buffers) (i : Nat) : Address := b.base + BitVec.ofNat 64 i

structure Sample (b : Buffers) (orig : Bytes) (i : Nat) (v : UInt8) : Prop where
  fits : i < b.extent
  value : orig (b.base.toNat+i) = v

variable {b : Buffers} {orig m : Bytes} {p : Profile} {i : Nat} {v : UInt8}

theorem Sample.read (h : Sample b orig i v) (g : Geometry p b) (view : View b m orig) :
    m (inputAt b i).toNat = v := by
  have atIndex : (inputAt b i).toNat = b.base.toNat+i :=
    HeapAlloc.Registered.offset_nat g.window (d := i) (w := 1) h.fits (by decide)
  have hit : b.window.Contains (inputAt b i) := by
    unfold Region.Contains
    rw [atIndex]
    change b.base.toNat ≤ _ ∧ _ < b.base.toNat + b.extent
    have := h.fits
    omega
  rw [view _ (.inr hit),atIndex,h.value]

theorem Window.sample {x : Input} {j : Nat} (w : Window b orig i x) (hj : j < x.size) :
    Sample b orig (i+j) x[j] := by
  have := w.within.fits
  refine ⟨by omega,?_⟩
  rw [← Nat.add_assoc];exact w.bytes j hj

end Quic.CertExts.Registered
