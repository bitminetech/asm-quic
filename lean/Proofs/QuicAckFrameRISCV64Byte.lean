import Proofs.QuicAckFrameCopy
import Proofs.QuicAckFrameRISCV64TransferLog

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


theorem bytePermit (a : Invocation) (v : Address) (hit : a.b.arena.Contains v) :
    canWrite a.b v 1 :=
  ⟨.inl rfl,Nat.mod_one _,.inr (.inl ⟨hit.1,hit.2⟩)⟩

theorem byteWrite (e : Loaded l a) (u : RAMMachine) {v : Address} (ok : a.b.arena.Contains v)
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

end Quic.AckFrame.RISCV64
