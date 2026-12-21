import Proofs.QuicPacketBuildRISCV64ZeroGrants

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Zero.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem zero_dest (e : Loaded load a) (k : AtZero a s)
    {i : Nat} (hi : i < 160) :
    let v := address (clearKey a).dst i
    canWrite a.b v 1 ∧ v.toNat = (clearKey a).dst.toNat + i := by
  have fit : i+1 ≤ 160 := by omega
  exact ⟨⟨by decide,Nat.mod_one _,.inr (.inl (inside_offset e.geometry.record (d := i)
    fit (by decide)))⟩,offset_nat e.geometry.record fit (by decide)⟩

theorem zero_injective (e : Loaded load a) (ok : canWrite a.b v 1)
    {u : Address} (eq : a.physical v = a.physical u) : v = u := by
  have inj := e.writeInjective _ u _ ok 0 (by decide)
  rw [show v + BitVec.ofNat 64 0 = v by simp] at inj
  exact inj eq

theorem zeroLength (e : Loaded load a) (k : AtZero a s) :
    ((zeroInput a s).call.remaining (zeroInput a s).map).toNat = 160 :=
  zero_length e k

theorem zero_placement (e : Loaded load a) (k : AtZero a s) :
    Quic.Zero.RISCV64.DestinationPlacement (zeroInput a s).call (zeroInput a s).map a.physical := by
  constructor
  · intro i j hi hj diff eq
    rw [zeroLength e k] at hi hj
    obtain ⟨ok,pos⟩ := zero_dest e k hi
    have pos2 := (zero_dest e k hj).2
    have same : address (clearKey a).dst i = address (clearKey a).dst j :=
      zero_injective e ok eq
    rw [same,pos2] at pos;omega
  · intro u reach need j hj
    have h := zero_reached e k reach
    rw [h.physical]
    exact e.writeLinear _ _ (h.write need) _ hj

theorem zero_entry (e : Loaded load a) (z : ZeroImage a) (k : AtZero a s) :
    Quic.Zero.RISCV64.Loaded (a.calls (zeroSite .linuxRV)) (zeroInput a s) := by
  refine ⟨(zeroTarget e.located).symm,?_,zero_ready e z k,k.sp,?_,?_,zero_grants e z k,
    zero_placement e k,?_⟩
  · rw [zero_key e k];exact zero_geometry e k z
  · exact e.geometry.nested_aligned
  · have pos : continuation (a.calls (zeroSite .linuxRV)) = a.b.entry + 76#64 :=
      Call.clear.afterCall e.incoming.1 e.located e.link
    change Sail.BitVec.access (continuation (a.calls (zeroSite .linuxRV))) 0 = 0#1
    rw [pos]
    apply halfword_aligned_of_toNat
    have := e.aligned
    rw [BitVec.toNat_add,show (76#64).toNat = 76 by rfl]
    omega
  · intro u away i hi eq
    rw [zeroLength e k] at hi away
    obtain ⟨ok,pos⟩ := zero_dest e k hi
    have same : address (clearKey a).dst i = u :=
      zero_injective e ok (BitVec.eq_of_toNat_eq eq.symm)
    apply away
    change Zero.Inside (clearKey a).dst (160) u
    unfold Zero.Inside
    rw [← same,pos]
    omega

end Quic.PacketBuild.RISCV64
