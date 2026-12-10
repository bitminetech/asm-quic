import EthLib.Cryptography.Aes.Block

namespace Quic.HpMask

open EthLib.Cryptography

/-- The complete AES block written by the internal QUIC header-protection ABI. -/
def block (key sample : Vector UInt8 16) : Vector UInt8 16 :=
  Aes.ciph .aes128 key sample

/-- Extracted AES branch of EthLib.Networking.Quic.Protection.headerMask at
c8ebfeda63e6603abb6e4db4531f2888bc6b49ec, with its dependent key type specialized. -/
def pinnedAesHeaderMask (key sample : Vector UInt8 16) : Vector UInt8 5 :=
  let block := Aes.ciph .aes128 key sample
  Vector.ofFn fun i => block[i.val]'(by omega)

theorem agreesWithPinned (key sample : Vector UInt8 16) :
    (Vector.ofFn fun (i : Fin 5) => (block key sample)[i.val]'(by omega)) =
      pinnedAesHeaderMask key sample := rfl

/-- CTR's first block XORs the input with the encryption of its initial counter. -/
def firstCtrBlock (key counter input : Vector UInt8 16) : Vector UInt8 16 :=
  EthLib.Base.xorBytes input (Aes.ciph .aes128 key counter)

theorem zeroCtrBlock (key sample : Vector UInt8 16) :
    firstCtrBlock key sample (Vector.replicate 16 0) = block key sample := by
  ext i h
  simp [firstCtrBlock, block, EthLib.Base.xorBytes]

end Quic.HpMask
