import Proofs.QuicFrameNewCidCopy
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Pad

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

theorem bytePermit (a : Invocation) (v : Address) (hit : a.b.arena.Contains v) :
    canWrite a.b v 1 :=
  ⟨.inl rfl,Nat.mod_one _,.inr (.inl ⟨hit.1,hit.2⟩)⟩

theorem byteWrite (e : Loaded load a) (u : RAMMachine) {v : Address} (ok : a.b.arena.Contains v)
    (value : BitVec 8) :
    ByteWrite (bytes a u) (bytes a (patch u (a.physical v) 1 value)) v (UInt8.ofBitVec value) := by
  intro q
  rw [store_bytes e (n := 1) (v := v) (s := u) v.isLt (bytePermit a v ok) value]
  unfold Write.apply
  dsimp only
  by_cases same : q = v
  · subst q
    rw [if_pos (by omega),if_pos rfl,Nat.sub_self,toLE_shift 1 8 value 0 (by decide)]
    simp
  · have neq : q.toNat ≠ v.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    rw [if_neg (by omega),if_neg same]

theorem read_copy {m : Bytes} (e : Loaded load a) {i : Nat} (hi : i < a.input.q.stop)
    (c : Epilogue a m s) (pkt : PacketSame a.b m (original a)) :
    let v := relativeAddress a.b.packet i
    mappedBytes (mapping a s) v 1 = octet a i := by
  let v := relativeAddress a.b.packet i
  have hit : a.b.source.Contains v := submem (octet_scope e hi)
    (x := v) (by change v.toNat ≤ v.toNat ∧ v.toNat < v.toNat + 1; omega)
  have val := (c.view.packet v hit).trans (congrArg UInt8.toBitVec (pkt v hit))
  change mappedBytes (mapping a s) v 1 = cpuRead (original a) v
  simpa [cpuRead,bytes,mappedBytesView,v.isLt] using val


theorem Epilogue.byte {m : Bytes} (c : Epilogue a m s) (e : Loaded load a)
    {v : Address} (ok : a.b.arena.Contains v) {off : Nat} (x : UInt8)
    (next : CallFrame a (storeStep load.actualEntry off s (a.physical v) 1 x.toBitVec)) :
    Epilogue a (edit m v x) (storeStep load.actualEntry off s (a.physical v) 1 x.toBitVec) := by
  let u := storeStep load.actualEntry off s (a.physical v) 1 x.toBitVec
  have put : ByteWrite (bytes a s) (bytes a u) v x :=
    byteWrite e (stage load.actualEntry off s) ok x.toBitVec
  have frame : Framed a u := by
    refine ⟨next,?_⟩
    intro y away
    have ne : y ≠ v := fun h => away.1 (h.symm ▸ ok)
    rw [put y,if_neg ne]
    exact c.frame.2 _ away
  refine ⟨frame,put.view c.view,?_,c.sp.storeKeep⟩
  apply c.spill.keep
  intro i hi
  exact put.spill e.geometry ok (save_cell e i hi).read

end Quic.FrameNewCid.RISCV64
