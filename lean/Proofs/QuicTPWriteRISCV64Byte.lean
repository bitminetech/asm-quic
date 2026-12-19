import Proofs.QuicTPWriteRISCV64Return
import Proofs.QuicTPWriteRISCV64Step
import Proofs.QuicTPWriteCopy

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

def moveBase (k : Fin 8) : Nat := ([68, 120, 170, 220, 270, 320, 368, 410] : List Nat)[k.val]

theorem fin8 (k : Fin 8) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega

theorem bytePermit (a : Invocation) (v : Address) (hit : a.b.arena.Contains v) :
    canWrite a.b v 1 :=
  ⟨.inl rfl,Nat.mod_one _,.inr (.inl ⟨hit.1,hit.2⟩)⟩

theorem byteWrite (e : Loaded l a) (u : RAMMachine) {v : Address} (ok : a.b.arena.Contains v)
    (value : BitVec 8) :
    ByteWrite (bytes a u) (bytes a (patch u (a.physical v) 1 value)) v (UInt8.ofBitVec value) := by
  intro q
  rw [store_bytes e (n := 1) (v := v) (s := u) v.isLt (bytePermit a v ok) value]
  unfold Quic.HeapAlloc.Write.apply
  dsimp only
  by_cases same : q = v
  · subst q
    rw [if_pos (by omega),if_pos rfl,Nat.sub_self,toLE_shift 1 8 value 0 (by decide)]
    simp
  · have neq : q.toNat ≠ v.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    rw [if_neg (by omega),if_neg same]

end Quic.TPWrite.RISCV64
