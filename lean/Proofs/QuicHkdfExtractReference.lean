import Reference.QuicHkdfExtract
import Proofs.AsmCrypto.HKDFSHA256.Reference

namespace Quic.HkdfExtract

open Crypto.Reference

theorem valid_none : valid none := by simp [valid,bytes]

theorem valid_present {data : List UInt8} : valid (some data) ↔ data.length = 32 := Iff.rfl

theorem count {x : Argument} (h : valid x) : (block x).bytes.size = 32 := by
  simpa [block, ByteArray.size] using h

theorem layout {x : Argument} (h : valid x) : (block x).WellFormed := by
  have size := count h
  unfold ByteList.WellFormed
  rw [size]
  simp [block]

theorem room {x : Argument} (h : valid x) : hmacScratchRequired (block x) ≤ 160 := by
  rw [hmacScratchRequired,count h]
  decide

theorem success (salt : Argument) {ikm : Argument} (h : valid ikm) :
    (hkdfExtract (block salt) (block ikm) 160).status = 0 := by
  rw [hkdfExtract_success _ _ _ (room h)]
  rfl

def mac (salt ikm : Argument) :=
  CryptoEth.Cryptography.Hash.Hmac.hmac32 (block salt).bytes (block ikm).bytes

theorem result (salt ikm : Argument) :
    reference salt ikm = (mac salt ikm).toArray.toList := by
  rw [reference, ← hkdfExtract_ethlib]
  rfl

theorem result_length (salt ikm : Argument) : (reference salt ikm).length = 32 := by
  rw [result,Array.length_toList,Vector.size_toArray]

theorem byte_at (salt ikm : Argument) (i : Fin 32) :
    (reference salt ikm)[i.val]? = some (mac salt ikm)[i] := by
  rw [result,Array.getElem?_toList, getElem?_pos _ _ (by simp [i.isLt])]
  rfl

end Quic.HkdfExtract

#print axioms Quic.HkdfExtract.success
#print axioms Quic.HkdfExtract.byte_at
