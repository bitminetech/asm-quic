import Expected.QuicFrameAckRISCV64DecoderRun
import Expected.QuicFrameAckRISCV64Invoke
import Expected.QuicFrameAckRISCV64SpaceCall
import Expected.QuicFrameAckSpaceLink
import Std.Tactic.BVDecide

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

open Quic.RISCV64.WordRAM
variable {k : SpaceID}

def pnKey (b : Buffers) (k : SpaceID) : Space.Registered.Public :=
  ⟨b.child .space,spaceIn .linuxRV b,spaceOut .linuxRV b,childSP .linuxRV b,resume b k.call⟩

def pnTrace (b : Buffers) (k : SpaceID) :=
  Space.Registered.trace .linuxRV (pnKey b k)

end Quic.FrameAck.RISCV64
