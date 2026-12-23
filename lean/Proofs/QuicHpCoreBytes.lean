import Proofs.QuicHpMaskCTR
import Proofs.AsmCrypto.HMACSHA256.EncodedByteList

namespace Quic.HpCore
open Quic.HpMask
open Crypto.HMACSHA256 (EncodedByteList)

abbrev Block := Vector UInt8 16

theorem payload (m : Arm64.Memory) (base : BitVec 64) (key sample : Block)
    (encoded : EncodedByteList m base (encrypted key sample)) (i : Fin 16) :
    m.read8 (base + 24#64 + BitVec.ofNat 64 i.val) = (block key sample)[i].toBitVec := by
  have bound : i.val < (encrypted key sample).bytes.size := by rw [encrypted_size]; exact i.isLt
  have byte := encoded.bytes ⟨i.val, bound⟩
  change m.read8 (base + BitVec.ofNat 64 (24 + i.val)) =
    (encrypted key sample).bytes[i.val]!.toBitVec at byte
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, getElem!_pos (encrypted key sample).bytes i.val bound] at byte
  rw [byte]
  have eq := congrArg (fun xs : List UInt8 => xs[i.val]?) (encrypted_block key sample)
  simp only [Array.getElem?_toList, Vector.getElem?_toList] at eq
  have lim : i.val < (encrypted key sample).bytes.data.size := bound
  rw [getElem?_pos (encrypted key sample).bytes.data i.val lim, getElem?_pos (block key sample) i.val i.isLt] at eq
  exact congrArg UInt8.toBitVec (Option.some.inj eq)

theorem zeroInput_layout : zeroInput.WellFormed := by unfold Crypto.Reference.ByteList.WellFormed; decide +kernel

end Quic.HpCore
