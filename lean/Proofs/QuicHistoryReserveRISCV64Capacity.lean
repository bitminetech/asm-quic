import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Header
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail

def powerWord (n : Nat) : Address :=
  Sail.shift_bits_left (1#64) (Sail.BitVec.extractLsb (BitVec.ofNat 64 n) ((Functions.log2_xlen : Int) - 1).toNat 0)

def quotient (x : Address) : Address :=
  to_bits_truncate (l := 64) (Int.tdiv (Sail.BitVec.toNatInt x) (Sail.BitVec.toNatInt (24#64)))

theorem capacityFormula {n : Nat} (range : 6 ≤ n ∧ n ≤ 40) :
    quotient (powerWord n + (-16)) = BitVec.ofNat 64 (payloadCapacity n) := by
  have all : ∀ i : Fin 35, quotient (powerWord (i.val+6) + (-16)) =
      BitVec.ofNat 64 (payloadCapacity (i.val+6)) := by decide +kernel
  have h := all ⟨n-6,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel range.1] at h
  exact h

theorem divCapacity {n : Nat} (range : 6 ≤ n ∧ n ≤ 40)
    (x : (rX_bits (.Regidx 5)).run s = .ok (powerWord n + (-16)) s)
    (y : (rX_bits (.Regidx 6)).run s = .ok (24#64) s) :
    (execute_DIV (.Regidx 6) (.Regidx 5) (.Regidx 21) true).run s =
      .ok (.Retire_Success ()) (setReg s .x21 (BitVec.ofNat 64 (payloadCapacity n))) := by
  simp only [execute_DIV,run_bind,run_pure,x,y]
  rw [← capacityFormula range]
  rfl

end Quic.HistoryReserve.RVBody
