import Reference.QuicInitialDerive
import Proofs.QuicDeriveKeysReference

namespace Quic.InitialDerive
open Crypto.Reference

variable {dcid : List UInt8}

theorem blockSize (xs : List UInt8) : (block xs).bytes.size = xs.length := by
  simp [block,ByteArray.size]

theorem layout (h : dcid.length ≤ 20) : (block dcid).WellFormed := by
  unfold ByteList.WellFormed
  rw [blockSize]
  simp [block]
  omega

theorem room (h : dcid.length ≤ 20) : hmacScratchRequired (block dcid) ≤ 128 := by
  rw [hmacScratchRequired,blockSize]
  omega

theorem success (h : dcid.length ≤ 20) :
    (hkdfExtract (block salt) (block dcid) 128).status = 0 := by
  rw [hkdfExtract_success _ _ _ (room h)]
  rfl

def mac (dcid : List UInt8) :=
  CryptoEth.Cryptography.Hash.Hmac.hmac32 (block salt).bytes (block dcid).bytes

theorem result (dcid : List UInt8) : initial dcid = (mac dcid).toArray.toList := by
  rw [initial,← hkdfExtract_ethlib]
  rfl

theorem initialSize (dcid : List UInt8) : (initial dcid).length = 32 := by
  rw [result,Array.length_toList,Vector.size_toArray]

theorem byte_at (dcid : List UInt8) (i : Fin 32) :
    (initial dcid)[i.val]? = some (mac dcid)[i] := by
  rw [result,Array.getElem?_toList,getElem?_pos _ _ (by simp [i.isLt])]
  rfl

theorem admitted (dcid : List UInt8) (side : Side) : Quic.ExpandLabel.Admitted (request dcid side) :=
  ⟨initialSize dcid,by change side.label.length ≤ 32;cases side <;> decide,
    by change 0 ≤ 32;decide,by change 32 ≤ 64;decide⟩

theorem secretSize (dcid : List UInt8) (side : Side) : (secret dcid side).length = 32 :=
  Quic.ExpandLabel.resultLength (request dcid side)

theorem keysSize (dcid : List UInt8) (side : Side) : (keys dcid side).length = 48 :=
  Quic.DeriveKeys.length _

theorem size (dcid : List UInt8) : (reference dcid).length = 96 := by
  rw [reference,List.length_append,keysSize,keysSize]

theorem literalsSize : literals.length = 60 := by decide

end Quic.InitialDerive

#print axioms Quic.InitialDerive.success
#print axioms Quic.InitialDerive.byte_at
#print axioms Quic.InitialDerive.size
