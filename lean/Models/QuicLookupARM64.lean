import Arm64.Trusted.ISA.Semantics
import Expected.QuicLookupImages

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
variable (k : TableKind)
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

def words : List (BitVec 32) :=
  (Linked.offsets .linuxArm k).map fun i =>
    BitVec.ofNat 32 ((Linked.image .linuxArm k)[i]!.toNat +
      256 * (Linked.image .linuxArm k)[i+1]!.toNat +
      65536 * (Linked.image .linuxArm k)[i+2]!.toNat +
      16777216 * (Linked.image .linuxArm k)[i+3]!.toNat)

def program (base : BitVec 64) : Program := Program.ofWords base (words k)

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin (words k).length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words k)[i.val]

def instruction (i : Nat) := (decode (words k)[i]!).getD (.b 0)

def address (pc : BitVec 64) (i : Nat) := pc + BitVec.ofNat 64 (4*i)

end Quic.Lookup.ARM64
