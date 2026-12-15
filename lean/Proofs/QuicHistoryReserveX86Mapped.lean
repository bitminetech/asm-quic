import Proofs.QuicHistoryReserveSaved
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Limit

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

attribute [local irreducible] readLE Write.apply
variable {m : Mem} {data : Bytes} {i : Nat}

theorem read8View (m : Mem) (a : Val) (fit : a.toNat + 8 ≤ 2^64) :
    m.readSize .q a = BitVec.ofNat 64 (readLE (bytes m) a.toNat 8) := by
  unfold bytes
  rw [HeapAlloc.X86_64.le8 m a fit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem putView (m : Mem) (a v : Val) (fit : a.toNat + 8 ≤ 2^64) :
    bytes (m.writeSize .q a v) = put (bytes m) a v.toNat := by
  unfold bytes
  funext j
  have eq := HeapAlloc.X86_64.write8_bytes m a.toNat v j fit
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [eq,put,Write.apply]
  dsimp only
  split
  · rename_i hit
    exact (HeapAlloc.X86_64.toLE_shift 8 v _ (by omega)).symm
  · rfl

theorem stateLoad (h : Matches (bytes m) c.d.b.ram data) (fit : i+8 ≤ c.d.b.extent) :
    m.readSize .q (Offset c.d.b.state i) = BitVec.ofNat 64 (readLE data i 8) := by
  have ok := HeapAlloc.Registered.inside_offset c.d.valid.state fit (by decide : 0 < 8)
  rw [read8View m (Offset c.d.b.state i) (Nat.le_trans ok.2 c.d.valid.state)]
  exact congrArg (BitVec.ofNat 64) (h.read c.d.valid.state fit (by decide : 0 < 8))

theorem orderLoad (h : Matches (bytes m) c.d.b.ram data) (fit : i+4 ≤ c.d.b.extent) :
    (m.readSize .d (Offset c.d.b.state i)).toNat = readLE data i 4 := by
  have ok := HeapAlloc.Registered.inside_offset c.d.valid.state fit (by decide : 0 < 4)
  exact (HeapAlloc.X86_64.le4 _ _ (Nat.le_trans ok.2 c.d.valid.state)).symm.trans
    (h.read c.d.valid.state fit (by decide : 0 < 4))


end Quic.HistoryReserve.X86_64
