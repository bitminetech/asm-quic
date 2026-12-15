import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Header

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem capacityFormula {n : Nat} (range : 6 ≤ n ∧ n ≤ 40) :
    (shift64 1 .LSL (BitVec.ofNat 64 n).toNat - 16) / 24 = BitVec.ofNat 64 (payloadCapacity n) := by
  have all : ∀ i : Fin 35,
      (shift64 1 .LSL (BitVec.ofNat 64 (i.val+6)).toNat - 16) / 24 =
        BitVec.ofNat 64 (payloadCapacity (i.val+6)) := by decide +kernel
  have h := all ⟨n-6,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel range.1] at h
  exact h

theorem decHeader (x : Address) :
    (AddWithCarry64 x (~~~(16#64)) true).1 = x - 16 := by
  simp [AddWithCarry64,BitVec.setWidth_add,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add]
  ac_rfl


end Quic.HistoryReserve.ARM64
