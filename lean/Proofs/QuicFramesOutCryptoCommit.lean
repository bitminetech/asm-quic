import Proofs.QuicFramesOutPublish
import Proofs.QuicFramesOutUpdate
import Proofs.QuicFramesOutPayloadData
import Proofs.QuicFramesOutLength
import Proofs.QuicFramesOutVarint

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

open Quic.StreamFree.Registered (written wordWritten)

def refWord (b : Buffers) (q : State) :=
  (sendWord b q <<< 48) ||| q.sent.toBitVec

def sentNext (b : Buffers) (q : State) := q.sent + UInt64.ofNat (sendCount b q)

def stagedPacket (b : Buffers) (q : State) (orig : Bytes) :=
  extend (extend (extend (extend q [6]) (VarField.offset.encoded b))
    (lengthBytes b q)) (payloadBytes b q orig)

def incremented (b : Buffers) (q : State) (orig : Bytes) :=
  Update.crypto.set (stagedPacket b q orig) (sentNext b q)

theorem canRecord (go : emitCrypto b q = true) : cryptoAllowed q = true :=
  ((cryptoCondition b (fun _ => 0) q).mp go).2.1

theorem recordRoom (go : emitCrypto b q = true) :
    q.app.gate.referenceCount.toNat < AddRef.capacity := by
  have ok := StreamOut.gateStep (g := q.app.gate) (canRecord go)
  omega

theorem nextWord (b : Buffers) (q : State) :
    (sentNext b q).toBitVec = q.sent.toBitVec + sendWord b q := rfl

theorem cryptoStep (h : DataView p b orig m (stagedPacket b q orig)) (g : Geometry p b) :
    DataView p b orig (written m (b.sprec+384) (q.sent.toBitVec + sendWord b q))
      (incremented b q orig) := by
  rw [← nextWord]
  apply h.store g .crypto
  intro _
  have avail : q.sent.toNat ≤ (readRequest b orig).crypto.length := h.within.available
  have start : b.cryptoSent.toNat ≤ q.sent.toNat := h.within.monotone
  have range := sentAdvance _ _ avail
  rw [sendCountEq] at range
  have len : (readRequest b orig).crypto.length = b.cryptoSize := by
    simp [readRequest,request,snapshot]
  unfold sentNext
  omega

theorem assembled (g : Geometry p b) (sent : q.sent = b.cryptoSent)
    (go : emitCrypto b q = true) (orig : Bytes) :
    elicited (recorded (incremented b q orig) (refWord b q)) = crypto (readRequest b orig) q := by
  have ok := (cryptoCondition b orig q).mp go
  have off : VarField.offset.encoded b = Vput.encode q.sent
      (by have := (readRequest b orig).cryptoBound;omega) := by
    unfold VarField.encoded
    have eq := (VarField.numberOffset g).trans sent.symm
    congr 1
  have len : lengthBytes b q = Vput2.encode (UInt64.ofNat (amount (readRequest b orig) q))
      (by have := amountBound (readRequest b orig) q;simp;omega) := by
    unfold lengthBytes
    congr 1
    rw [sendCountEq]
    rfl
  unfold crypto
  rw [dif_pos ok]
  simp only [incremented,stagedPacket,Update.set,elicited,recorded,packetStep,extend,
    sentNext,refWord,recovery,cryptoRef,StreamOut.nextGate,cryptoBytes,off,len,
    payloadBytes,sendCountEq,sendWord,List.append_assoc,List.cons_append,List.nil_append]
  <;> rfl

end Quic.FramesOut.Registered
