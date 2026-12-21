import Proofs.QuicFramesOutGateCost
import Proofs.QuicFramesOutGuard
import Proofs.QuicFramesOutCryptoWords

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {m : Bytes} {q t : State} {n : Nat}

def cryptoAllowed (q : State) := MayElicit.allowed {q.app.gate with needsReference := 1}
def free (b : Buffers) (q : State) := 1184 - (b.start + q.app.wire.length)
def emitCrypto (b : Buffers) (q : State) :=
  decide (q.sent.toNat < b.cryptoSize) && cryptoAllowed q && decide (11 < free b q)

theorem cryptoCondition (b : Buffers) (m : Bytes) (q : State) :
    emitCrypto b q = true ↔ q.sent.toNat < (readRequest b m).crypto.length ∧
      MayElicit.allowed {q.app.gate with needsReference := 1} ∧
      11 < q.room (readRequest b m) := by
  have eq : (readRequest b m).crypto.length = b.cryptoSize := by
    simp [readRequest,request,StreamRead.snapshot]
  rw [eq]
  simp only [emitCrypto,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  rfl

theorem skipCrypto (no : emitCrypto b q = false) (m : Bytes) : crypto (readRequest b m) q = q :=
  dif_neg (fun h => Bool.false_ne_true (no.symm.trans ((cryptoCondition b m q).mpr h)))

theorem emitCryptoEq (b : Buffers) (same : Same q t) : emitCrypto b q = emitCrypto b t := by
  unfold emitCrypto cryptoAllowed free
  rw [same.sent,same.app.gate,same.app.length]

def payloadRoom (b : Buffers) (q : State) := b.limit - b.atByte q.app.wire.length - 11

theorem payloadRoomNat (fit : b.start + q.app.wire.length ≤ 1184) (ok : emitCrypto b q = true) :
    (payloadRoom b q).toNat = free b q - 11 := by
  have room := ((cryptoCondition b (fun _ => 0) q).mp ok).2.2
  change 11 < free b q at room
  have eq : (b.limit - b.atByte q.app.wire.length).toNat = free b q := roomNat fit
  unfold payloadRoom
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,eq]; exact Nat.le_of_lt room),eq]
  rfl

theorem afterAckSent (b : Buffers) (m : Bytes) : (afterAck b m).sent = b.cryptoSent := by
  unfold afterAck ack
  dsimp only
  split <;> rfl

end Quic.FramesOut.Registered
