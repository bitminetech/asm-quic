import Arm64.Trusted.ISA.Semantics
import Expected.QuicStreamLostImages

namespace Quic.StreamLoss.ARM64
open Arm64
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

def words : List (BitVec 32) :=
  Quic.StreamLost.Linked.armOffsets.map fun i =>
    BitVec.ofNat 32 (Quic.StreamLost.Linked.armBytes[i]!.toNat +
      256 * Quic.StreamLost.Linked.armBytes[i+1]!.toNat +
      65536 * Quic.StreamLost.Linked.armBytes[i+2]!.toNat +
      16777216 * Quic.StreamLost.Linked.armBytes[i+3]!.toNat)

def program (base : BitVec 64) : Program := Program.ofWords base words

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

def instruction (i : Nat) := (decode words[i]!).getD (.b 0)

def address (pc : BitVec 64) (i : Nat) := pc + BitVec.ofNat 64 (4*i)

end Quic.StreamLoss.ARM64
