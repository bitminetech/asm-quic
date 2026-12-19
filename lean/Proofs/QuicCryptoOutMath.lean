import Reference.QuicCryptoOut
import Proofs.QuicTlsAppendReference

namespace Quic.CryptoOut
open Quic.HeapAlloc (Bytes readLE)

theorem rollback (mem msg : Bytes) (q : Request) :
    (reference mem msg q).status ≠ 0 → (reference mem msg q).state = mem := by
  unfold reference
  dsimp only
  split
  · split
    · split <;> simp
    · simp
  · split <;> simp

theorem capacityTest (used queued n : Nat) :
    (used + n ≤ TlsAppend.capacity ∧ queued + n ≤ room) ↔
      n ≤ room ∧ used ≤ TlsAppend.capacity - n ∧ queued ≤ room - n := by
  unfold TlsAppend.capacity room
  omega

theorem fits (used n : Nat) (enough : used + n ≤ TlsAppend.capacity) :
    TlsAppend.fits used n := by
  unfold TlsAppend.fits
  omega

@[simp] theorem blockLength (mem : Bytes) (pos n : Nat) :
    (readBlock mem pos n).length = n := by simp [readBlock]

theorem blockAppend (mem msg : Bytes) (base used n len : Nat) (room : used + n ≤ len) :
    readBlock (append mem msg base used n) base len =
      (readBlock mem base len).take used ++ readBlock msg 0 n ++
        (readBlock mem base len).drop (used + n) := by
  apply List.ext_getElem
  · simp only [blockLength, List.length_append, List.length_take, List.length_drop]
    omega
  intro i hi hj
  rw [blockLength] at hi
  have left : ((readBlock mem base len).take used).length = used := by
    rw [List.length_take, blockLength]
    omega
  have both : ((readBlock mem base len).take used ++ readBlock msg 0 n).length = used + n := by
    rw [List.length_append, left, blockLength]
  by_cases h : i < used + n
  · rw [List.getElem_append_left (by omega)]
    by_cases before : i < used
    · rw [List.getElem_append_left (by omega), List.getElem_take]
      simp only [readBlock, List.getElem_ofFn, append, if_neg (by omega : ¬(base + used ≤ base + i ∧ base + i < base + used + n))]
    · rw [List.getElem_append_right (by omega)]
      simp only [readBlock, List.getElem_ofFn, append, if_pos (by omega : base + used ≤ base + i ∧ base + i < base + used + n), Nat.zero_add]
      congr 1
      unfold readBlock at left
      omega
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    simp only [readBlock, List.getElem_ofFn, append, if_neg (by omega : ¬(base + used ≤ base + i ∧ base + i < base + used + n))]
    congr 1
    unfold readBlock at both
    omega

theorem transcript (mem msg : Bytes) (base used n : Nat)
    (enough : used + n ≤ TlsAppend.capacity) :
    TlsAppend.reference used n (readBlock mem base TlsAppend.capacity) (readBlock msg 0 n) =
    (0, used + n, readBlock (append mem msg base used n) base TlsAppend.capacity) := by
  rw [TlsAppend.reference, if_pos (fits used n enough), blockAppend _ _ _ _ _ _ enough]

open EthLib.Networking.Quic.Tls

/-- A validated message extends ETHLIB's live transcript, including when
the caller has prepared the replacement prefix for HelloRetryRequest. -/
theorem appendUpstream (original : Transcript) (encoded : ByteArray) (retried : Bool)
    (mem msg : Bytes) (base used : Nat)
    (source : readBlock msg 0 encoded.size = encoded.data.toList)
    (enough : used + encoded.size ≤ TlsAppend.capacity)
    (valid : TlsAppend.validatedPrefix original encoded
      ((readBlock mem base TlsAppend.capacity).take used).toByteArray retried) :
    original.append encoded = .ok
      ⟨((readBlock (append mem msg base used encoded.size) base TlsAppend.capacity).take
          (used + encoded.size)).toByteArray, retried⟩ := by
  have h := TlsAppend.storedAgrees original encoded retried used
    (readBlock mem base TlsAppend.capacity) (fits _ _ enough)
    (by rw [blockLength]; omega) valid
  have result := transcript mem msg base used encoded.size enough
  rw [source] at result
  simp only [result] at h
  exact h

end Quic.CryptoOut
