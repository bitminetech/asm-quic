import Expected.QuicOnAckBranch
import Expected.QuicOnAckRISCV64Step
import Expected.QuicOnAckShared
import Expected.QuicTPWriteRISCV64Platform

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def callOffset : Call → Nat
  | .choose => 76
  | .lookup => 296
  | .retire => 450
  | .sample => 514
  | .detect => 538
  | .rescan => 566
  | .grow => 632
  | .tidy => 652
  | .evidence => 684
  | .timer => 716

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 4)

end Quic.OnAck.RISCV64
