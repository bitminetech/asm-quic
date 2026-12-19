import Proofs.QuicTPWriteAppendByte
import Proofs.QuicTPWriteRISCV64Limits

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

theorem Carry.steady (h : Carry a s) (f : Steady s t) : Carry a t := by
  apply h.next
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl <;> exact f _ (by simp [ScratchRegister])

theorem Cursor.copyID {idx : Fin 8} {ptr : Address} {ys : List UInt8}
    (h : Cursor l a m xs (moveBase idx) s) (e : Loaded l a)
    (wire : FromBytes .linuxRV a.b (bytes a s) ptr ys)
    (fit : xs.length + ys.length ≤ 88)
    (src : HasWord s 11 ptr) (count : HasWord s 12 (BitVec.ofNat 64 ys.length)) :
    ∃ t, Runs a (copyLog a.b idx ptr xs.length ys.length) s t ∧
      Scoped .linuxRV a.b (copyLog a.b idx ptr xs.length ys.length) ∧
      Cursor l a m (xs ++ ys) (moveBase idx + 18) t := by
  obtain ⟨t,run,d⟩ := copyBytes e wire fit h.pc h.dst src count h.sp
  refine ⟨t,run,copyScope e idx wire fit,d.pc,h.data.copy e.geometry d.data,
    h.carry.steady d.kept,?_,d.sp⟩
  rw [List.length_append]
  exact d.dst

end Quic.TPWrite.RISCV64
