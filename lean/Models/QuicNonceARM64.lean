import Models.QuicVlenARM64

namespace Quic.Nonce.ARM64
open Arm64

def words : List (BitVec 32) :=
  [0xf9400803, 0xb9401804, 0xf9400025, 0xdac00ca5, 0xca058063, 0xd360fca6,
   0x4a060084, 0xf9000043, 0xb9000844, 0xb9000c5f, 0xd2800000, 0xd65f03c0]

def imageBytes : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

end Quic.Nonce.ARM64
