import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)

variable {b : Buffers} {m : Bytes} {q t : State}

def unsent (b : Buffers) (q : State) := BitVec.ofNat 64 b.cryptoSize - q.sent.toBitVec
def takeAll (b : Buffers) (q : State) := b.cryptoSize - q.sent.toNat ≤ free b q - 11
instance (b : Buffers) (q : State) : Decidable (takeAll b q) := by unfold takeAll;infer_instance

def sendCount (b : Buffers) (q : State) := min (b.cryptoSize - q.sent.toNat) (free b q - 11)
def sendWord (b : Buffers) (q : State) := BitVec.ofNat 64 (sendCount b q)

theorem sendCountEq (b : Buffers) (q : State) (m : Bytes) :
    amount (readRequest b m) q = sendCount b q := by
  have eq : (readRequest b m).crypto.length = b.cryptoSize := by
    simp [readRequest,request,StreamRead.snapshot]
  rw [amount,eq]
  rfl

theorem sendCountPos (ok : emitCrypto b q = true) : 0 < sendCount b q := by
  simp only [emitCrypto,Bool.and_eq_true,decide_eq_true_eq] at ok
  unfold sendCount
  omega

theorem takeAllEq (b : Buffers) (same : Same q t) : takeAll b q ↔ takeAll b t := by
  unfold takeAll free
  rw [same.sent,same.app.length]

theorem unsentNat (ok : emitCrypto b q = true) :
    (unsent b q).toNat = b.cryptoSize - q.sent.toNat := by
  simp only [emitCrypto,Bool.and_eq_true,decide_eq_true_eq] at ok
  have len : (BitVec.ofNat 64 b.cryptoSize).toNat = b.cryptoSize := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (cryptoSmall b)]
  rw [unsent,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,len];exact Nat.le_of_lt ok.1.1),len]
  rfl

theorem takeAllIff (fit : b.start + q.app.wire.length ≤ 1184) (ok : emitCrypto b q = true) :
    (unsent b q).toNat ≤ (payloadRoom b q).toNat ↔ takeAll b q := by
  rw [unsentNat ok,payloadRoomNat fit ok]
  rfl

theorem sendWordAll (ok : emitCrypto b q = true) (pick : takeAll b q) :
    unsent b q = sendWord b q := by
  rw [sendWord,sendCount,Nat.min_eq_left pick,← unsentNat ok,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem sendWordPart (fit : b.start + q.app.wire.length ≤ 1184)
    (ok : emitCrypto b q = true) (pick : ¬ takeAll b q) :
    payloadRoom b q = sendWord b q := by
  unfold takeAll at pick
  rw [sendWord,sendCount,Nat.min_eq_right (Nat.le_of_not_ge pick),
    ← payloadRoomNat fit ok,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Quic.FramesOut.Registered
