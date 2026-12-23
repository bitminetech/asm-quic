import Reference.QuicHpMask
import Reference.AsmCrypto.AES128CTR

namespace Quic.HpMask

open Crypto.Reference

def zeroInput : ByteList := ⟨40, 24, ⟨Array.replicate 16 0⟩⟩

def encrypted (key sample : Vector UInt8 16) : ByteList :=
  ⟨40, 24, aes128CtrXor (aes128Expand key) sample zeroInput.bytes .full⟩

theorem linkedReference (key sample : Vector UInt8 16) :
    aes128Ctr key sample zeroInput 40 = (0, some (encrypted key sample)) := by
  rw [aes128Ctr, if_neg (by decide)]
  rfl

private theorem zeroXor (xs : List UInt8) :
    List.zipWith (fun x y => x ^^^ y) (List.replicate xs.length (0 : UInt8)) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, ih]

theorem encrypted_size (key sample : Vector UInt8 16) :
    (encrypted key sample).bytes.size = 16 := by
  unfold encrypted
  dsimp only
  rw [aes128CtrXor_size]
  rfl

theorem encrypted_block (key sample : Vector UInt8 16) :
    (encrypted key sample).bytes.data.toList = (block key sample).toList := by
  have h := CryptoEth.Cryptography.Aes.ctr_block
    (CryptoEth.Cryptography.Aes.cipher 10 (aes128Expand key)) 128 sample zeroInput.bytes 0
  change ((encrypted key sample).bytes.data.toList.drop 0).take 16 =
    List.zipWith (fun x y => x ^^^ y) (List.replicate 16 (0 : UInt8)) (block key sample).toList at h
  rw [List.drop_zero, List.take_of_length_le (by rw [Array.length_toList]; exact Nat.le_of_eq (encrypted_size ..))] at h
  rw [h]
  simpa only [Vector.length_toList] using zeroXor (block key sample).toList

end Quic.HpMask
