import Proofs.QuicStreamFreeRISCV64Borrow
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {v : Address}

theorem lookup_input (e : Loaded load a) (f : Framed a s)
    (t : Borrow .linuxRV (buffers a) (inputCell (buffers a)) (outputCell (buffers a)) v) :
    lookupScope a v 8 (.Load .Data) ∧
    OrdinaryRead (mapping a s) s v 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s := by
  obtain ⟨map,read,mask,_⟩ := e.loads s f.1 v 8
    ⟨.inr rfl,t.aligned,t.read.imp_right Or.inr⟩
  refine ⟨.inr ⟨rfl,rfl,?_⟩,⟨_,map,read⟩,mask⟩
  apply t.location.imp_right
  intro eq
  rw [eq,inputCell,frameBase]
  bv_omega

theorem lookup_dest (a : Invocation) :
    outputCell (buffers a) = lookupOutput a := by
  unfold outputCell frameBase lookupOutput
  bv_omega

theorem lookup_fetch (e : Loaded load a) (k : Part) {i : Nat}
    (fit : i < (k.region .linuxRV (buffers a)).size) :
    let pc := (k.region .linuxRV (buffers a)).base + BitVec.ofNat 64 i
    lookupScope a pc 4 (.InstructionFetch ()) ∧
    lookupScope a pc 2 (.InstructionFetch ()) ∧
    lookupScope a (pc + 2) 2 (.InstructionFetch ()) := by
  have site := e.geometry.site k fit
  have mem := k.member .linuxRV (buffers a)
  refine ⟨.inl ⟨rfl,.inr rfl,_,mem,.inl site⟩,
    .inl ⟨rfl,.inl rfl,_,mem,.inl site⟩,.inl ⟨rfl,.inl rfl,_,mem,.inr ?_⟩⟩
  rw [BitVec.add_sub_cancel]
  exact site

theorem lookup_even (x : Address) (align : x.toNat % 4 = 0) (i : Nat) (even : i % 2 = 0) :
    Sail.BitVec.access (x + BitVec.ofNat 64 i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Quic.StreamFree.RISCV64
