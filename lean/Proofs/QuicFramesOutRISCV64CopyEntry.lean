import Proofs.QuicFramesOutRISCV64CopyGrants

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Quic.FramesOut.State} {d : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem copy_dest (e : Loaded load a) (k : AtCopy a r d s)
    {i : Nat} (hi : i < sendCount a.b r) :
    let v := address (payload a r d).dst i
    canWrite a.b v 1 ∧ v.toNat = (payload a r d).dst.toNat + i := by
  have fit := k.room.fit
  refine ⟨⟨by decide,Nat.mod_one _,?_⟩,k.room.dstNat e.geometry hi⟩
  change writes .linuxRV a.b (Quic.StreamRead.address (a.b.atByte d) i) 1
  rw [atByte_add];exact e.geometry.atByteWrite (by omega)

theorem copy_injective (e : Loaded load a) (ok : canWrite a.b v 1)
    {u : Address} (eq : a.physical v = a.physical u) : v = u := by
  have inj := e.writeInjective _ u _ ok 0 (by decide)
  rw [show v + BitVec.ofNat 64 0 = v by simp] at inj
  exact inj eq

theorem copyLength (e : Loaded load a) (k : AtCopy a r d s) :
    ((copyInput a r d s).call.remaining (copyInput a r d s).map).toNat = sendCount a.b r :=
  copy_length e k

theorem copy_placement (e : Loaded load a) (k : AtCopy a r d s) :
    Quic.Copy.RISCV64.DestinationPlacement (copyInput a r d s).call (copyInput a r d s).map a.physical := by
  constructor
  · intro i j hi hj diff eq
    rw [copyLength e k] at hi hj
    obtain ⟨ok,pos⟩ := copy_dest e k hi
    have pos2 := (copy_dest e k hj).2
    have same : address (payload a r d).dst i = address (payload a r d).dst j :=
      copy_injective e ok eq
    rw [same,pos2] at pos;omega
  · intro u reach need j hj
    have h := copy_reached e k reach
    rw [h.physical]
    exact e.writeLinear _ _ (h.write need) _ hj

theorem copy_entry (e : Loaded load a) (z : CopyImage a) (k : AtCopy a r d s) :
    Quic.Copy.RISCV64.Loaded (a.calls (copySite .linuxRV)) (copyInput a r d s) := by
  refine ⟨(copyTarget e.located).symm,?_,copy_ready e z k,k.sp,?_,?_,copy_grants e z k,
    copy_placement e k,fun _ _ => rfl,?_⟩
  · rw [copy_key e k];exact copy_geometry e k z
  · exact e.geometry.nested_aligned
  · have pos : continuation (a.calls (copySite .linuxRV)) = a.b.entry + 700#64 :=
      Call.cryptoCopy.afterCall e.incoming.1 e.located e.link
    change Sail.BitVec.access (continuation (a.calls (copySite .linuxRV))) 0 = 0#1
    rw [pos]
    apply halfword_aligned_of_toNat
    have := e.aligned
    rw [BitVec.toNat_add,show (700#64).toNat = 700 by rfl]
    omega
  · intro u away i hi eq
    rw [copyLength e k] at hi away
    obtain ⟨ok,pos⟩ := copy_dest e k hi
    have same : address (payload a r d).dst i = u :=
      copy_injective e ok (BitVec.eq_of_toNat_eq eq.symm)
    apply away
    change Copy.Inside (payload a r d).dst (sendCount a.b r) u
    unfold Copy.Inside
    rw [← same,pos]
    omega

end Quic.FramesOut.RISCV64
