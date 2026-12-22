import Expected.QuicFrameAckDecoderLink
import Expected.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.Registered (Event)
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def callOffset : Call → Nat
  | .header => 76
  | .choose => 100
  | .first => 214
  | .extra => 326
  | .ecn => 426
  | .recover => 468

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 4)

def callEvent (b : Buffers) (j : Call) : Event :=
  let pc := address b.entry (callOffset j)
  ⟨pc,fetchWidth pc (callOffset j),[]⟩

end Quic.FrameAck.RISCV64
