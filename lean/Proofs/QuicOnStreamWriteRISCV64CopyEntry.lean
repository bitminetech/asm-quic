import Proofs.QuicOnStreamWriteRISCV64CopyGrants
import Proofs.RISCV64ResidentWord

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem dest_position (g : Geometry .linuxRV a.b) {n i : Nat}
    (fit : inside a.b.arena v n) (hi : i < n) :
    canWrite a.b (address v i) 1 ∧ (address v i).toNat = v.toNat + i := by
  have valid : (Region.mk v n).Valid := subvalid g.state fit
  exact ⟨⟨.inl rfl,by omega,.inl (Quic.StreamFree.Registered.subinside fit
    (inside_offset valid (d := i) (w := 1) hi (by decide)))⟩,
    offset_nat valid (d := i) (w := 1) hi (by decide)⟩

theorem copy_dest (e : Loaded load a) (room : Space a.x) (more : 0 < a.x.count)
    {i : Nat} (hi : i < a.x.count) :
    let v := address (payload a).dst i
    canWrite a.b v 1 ∧ v.toNat = (payload a).dst.toNat + i := by
  have grant := e.geometry.copyGrant e.input room more
  exact dest_position e.geometry grant.target hi

theorem copy_injective (e : Loaded load a) (ok : canWrite a.b v 1)
    {u : Address} (eq : a.physical v = a.physical u) : v = u := by
  have inj := e.writeInjective _ u _ ok 0 (by decide)
  rw [show v + BitVec.ofNat 64 0 = v by simp] at inj
  exact inj eq

theorem copy_length (e : Loaded load a) (k : CopyReady a s) :
    ((copyInput a s).call.remaining (copyInput a s).map).toNat = a.x.count := by
  have eq := congrArg BitVec.toNat (copy_amount e k)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.input.smallCount] at eq
  exact eq

theorem copy_placement (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) :
    Quic.Copy.RISCV64.DestinationPlacement (copyInput a s).call (copyInput a s).map a.physical := by
  constructor
  · intro i j hi hj diff eq
    rw [copy_length e k] at hi hj
    obtain ⟨ok,pos⟩ := copy_dest e room more hi
    have pos2 := (copy_dest e room more hj).2
    have same : address (payload a).dst i = address (payload a).dst j :=
      copy_injective e ok eq
    rw [same,pos2] at pos;omega
  · intro u reach need j hj
    have h := copy_reached e k room more reach
    rw [h.physical]
    exact e.writeLinear _ _ (h.write need) _ hj

theorem copy_entry (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) :
    Quic.Copy.RISCV64.Loaded a.calls.copy (copyInput a s) := by
  refine ⟨e.located.copy,?_,copy_ready e k,k.held.sp,?_,?_,copy_grants e k room more,
    copy_placement e k room more,fun _ _ => rfl,?_⟩
  · rw [copy_key e k];exact copy_geometry e room more
  · change (frameBase a.b).toNat % 16 = 0
    rw [frame_eq];exact e.geometry.fp_aligned
  · change Sail.BitVec.access (continuation a.calls.copy) 0 = 0#1
    rw [← copy_ret e]
    change Sail.BitVec.access (a.b.entry + 158#64) 0 = 0#1
    apply halfword_aligned_of_toNat
    have := e.alignment
    rw [e.located.entry,BitVec.toNat_add,show (158#64).toNat = 158 by rfl]
    omega
  · intro u away i hi eq
    rw [copy_length e k] at hi away
    obtain ⟨ok,pos⟩ := copy_dest e room more hi
    have same : address (payload a).dst i = u :=
      copy_injective e ok (BitVec.eq_of_toNat_eq eq.symm)
    apply away
    change Copy.Inside (payload a).dst a.x.count u
    unfold Copy.Inside
    rw [← same,pos]
    omega

end Quic.OnStreamWrite.RISCV64
