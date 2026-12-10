import Arm64.Trusted.ISA.Semantics

namespace Quic.Vget.ARM64
open Arm64

/-- Exact leaf image in instruction-word order. -/
def words : List (BitVec 32) :=
  [0xf9400025, 0xb4000265, 0x39400003, 0xd346fc66, 0xd2800024, 0x9ac62084,
   0xeb0400bf, 0x540001a3, 0xf9000044, 0x92401466, 0xd2800027, 0xeb0400ff,
   0x540000a2, 0x38676803, 0xaa062066, 0x910004e7, 0x17fffffb, 0xf9000446,
   0xd2800000, 0xd65f03c0, 0xd2800040, 0xd65f03c0]

def imageBytes : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

end Quic.Vget.ARM64
