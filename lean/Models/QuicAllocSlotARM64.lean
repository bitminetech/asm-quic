import Arm64.Trusted.ISA.Semantics

namespace Quic.AllocSlot.ARM64

open Arm64

abbrev Word := BitVec 64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf9400042, 0xaa0003e4, 0xb4000261, 0xb9400485, 0x34000085,
   0x8b020084, 0xd1000421, 0x17fffffb, 0xb9400085, 0x110004a5, 0xb9000085,
   0x52800025, 0xb9000485, 0xd1002042, 0xf822689f, 0xf100205f, 0x54ffffa1,
   0xcb000084, 0xf9000064, 0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def image : List UInt8 := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ m.canExec address 4 = true ∧ m.read32 address = words[i.val]

end Quic.AllocSlot.ARM64
