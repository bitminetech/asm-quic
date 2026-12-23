import Proofs.QuicUnprotectRISCV64Dispatch

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


structure Moving (p : Placement) (base : Address) (s z t : RAMMachine) (i k : Nat) : Prop where
  pos : At p base s t 124
  sp : HasWord t 2 (stack s)
  key : HasWord t 9 (keys s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  init : Native.Initialized t
  dst : HasWord t 10 (atByte (pointers s).hp.sample i)
  src : HasWord t 11 (atByte (pointers s).source i)
  count : HasWord t 12 (BitVec.ofNat 64 k)
  data : Quic.Copy.Copied (view p z).byteAt (view p t).byteAt (pointers s).hp.sample (pointers s).source i

theorem sourceGrant (fit : (pointers s).fits) (hi : i < 16) :
    readAt p s (atByte (pointers s).source i) 1 := by
  rw [Args.sourceAt,plus]
  unfold Args.fits at fit
  exact .inr (.inl ⟨.inl rfl,(pointers s).pn.toNat + 4 + i,
    show (pointers s).pn.toNat + 4 + i+1 ≤ (pointers s).total.toNat by omega,rfl,Nat.mod_one _⟩)

theorem sampleGrant (hi : i < 16) :
    writeAt p s (atByte (pointers s).hp.sample i) 1 :=
  .inr (.inr ⟨.inl rfl,i,by omega,rfl,Nat.mod_one _⟩)

theorem extendByte (e : Entry p base s perm) (fit : (pointers s).fits)
    (hi : i < 16)
    (data : Quic.Copy.Copied (view p z).byteAt (view p t).byteAt (pointers s).hp.sample (pointers s).source i) :
    let u := store p t next (atByte (pointers s).hp.sample i) 1
      (((mappedBytes (view p t) (atByte (pointers s).source i) 1).zeroExtend 64).setWidth 8)
    Quic.Copy.Copied (view p z).byteAt (view p u).byteAt (pointers s).hp.sample (pointers s).source (i+1) := by
  intro u
  apply Quic.Copy.extend e.buffers.dst.bound (e.buffers.source fit).bound
    (.inr (e.buffers.separate fit)) data hi
  · intro j hj
    have eq : j = 0 := by omega
    subst j
    change (view p u).byteAt (atByte (pointers s).hp.sample i) = (view p t).byteAt _
    unfold u
    rw [atByteStore]
    change (((view p t).byteAt (atByte (pointers s).source i)).zeroExtend 64).setWidth 8 = _
    simp [BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le,Quic.Copy.address,atByte]
  · intro a sep
    apply outside e (sampleGrant hi)
    intro j hj
    change a ≠ atByte (atByte (pointers s).hp.sample i) j
    rw [plus];exact sep j hj

end Quic.Unprotect.RISCV64
