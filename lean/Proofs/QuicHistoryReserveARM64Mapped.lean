import Proofs.QuicHistoryReserveSaved
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Limit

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

attribute [local irreducible] readLE Write.apply
variable {m : Memory} {data : Bytes} {i : Nat}

theorem read8View (m : Memory) (a : Address) (fit : a.toNat + 8 ≤ 2^64) :
    m.read64 a = BitVec.ofNat 64 (readLE (bytes m) a.toNat 8) := by
  unfold bytes
  rw [HeapAlloc.ARM64.le64 m a fit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem putView (m : Memory) (a v : Address) (fit : a.toNat + 8 ≤ 2^64) :
    bytes (m.write64 a v) = put (bytes m) a v.toNat := by
  unfold bytes
  have h := HeapAlloc.ARM64.write64_bytes m a.toNat v fit
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at h
  funext j
  have eq := congrFun h j
  rw [eq,put,Write.apply]
  dsimp only
  split
  · rename_i hit
    apply UInt8.toNat_inj.mp
    have lt : j-a.toNat < 8 := by omega
    simp [EthLib.Base.ByteOrder.toLE,Vector.getD,lt,Nat.shiftRight_eq_div_pow]
  · rfl

theorem stateLoad (h : Matches (bytes m) c.d.b.ram data) (fit : i+8 ≤ c.d.b.extent) :
    m.read64 (Offset c.d.b.state i) = BitVec.ofNat 64 (readLE data i 8) := by
  have ok := HeapAlloc.Registered.inside_offset c.d.valid.state fit (by decide : 0 < 8)
  rw [read8View m (Offset c.d.b.state i) (Nat.le_trans ok.2 c.d.valid.state)]
  exact congrArg (BitVec.ofNat 64) (h.read c.d.valid.state fit (by decide : 0 < 8))

theorem orderLoad (h : Matches (bytes m) c.d.b.ram data) (fit : i+4 ≤ c.d.b.extent) :
    (m.read32 (Offset c.d.b.state i)).toNat = readLE data i 4 := by
  have ok := HeapAlloc.Registered.inside_offset c.d.valid.state fit (by decide : 0 < 4)
  exact (HeapAlloc.ARM64.le32 _ _ (Nat.le_trans ok.2 c.d.valid.state)).symm.trans
    (h.read c.d.valid.state fit (by decide : 0 < 4))


end Quic.HistoryReserve.ARM64
