import Proofs.QuicFramesOutPublic

namespace Quic.FramesOut
open Registered (Buffers Byte Word request initial packetAt view)
open Quic.AppFrames.Registered (Slot entry)

variable {b : Buffers} {s t : State} {m m' : Byte} {w w' : Word}

theorem cryptoLength (q : Request) (s : State) (h : s.sent.toNat < q.crypto.length) :
    (cryptoBytes q s h).length =
      3 + (Vput.encode s.sent (by have := q.cryptoBound; omega)).length + amount q s := by
  have fit : amount q s ≤ q.crypto.length - s.sent.toNat := Nat.min_le_left _ _
  simp only [cryptoBytes,List.length_cons,List.length_append,List.length_nil,Vput2.encode_bytes,
    List.length_take,List.length_drop,Nat.min_eq_left fit]
  omega

theorem Same.cryptoLength (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte)
    (x : s.sent.toNat < (request b w m).crypto.length)
    (y : t.sent.toNat < (request b w' m').crypto.length) :
    (cryptoBytes (request b w m) s x).length = (cryptoBytes (request b w' m') t y).length := by
  rw [FramesOut.cryptoLength,FramesOut.cryptoLength,h.amount b w w' m m']
  congr 2
  exact congrArg List.length (by congr 1;exact h.sent)

def sendCrypto (q : Request) (s : State) (a : s.sent.toNat < q.crypto.length) : State :=
  let pkt := AddRef.append s.app.packet s.app.gate.referenceCount.toNat (cryptoRef q s)
  {s with
    sent := s.sent + UInt64.ofNat (amount q s),
    app := {s.app with
      gate := StreamOut.nextGate s.app.gate, packet := marked s.app.gate pkt,
      wire := s.app.wire ++ cryptoBytes q s a}}

theorem Same.sendCrypto (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte)
    (x : s.sent.toNat < (request b w m).crypto.length)
    (y : t.sent.toNat < (request b w' m').crypto.length) :
    Same (FramesOut.sendCrypto (request b w m) s x) (FramesOut.sendCrypto (request b w' m') t y) := by
  refine ⟨⟨h.app.flags,h.app.pending,h.app.conn,?_,?_,?_,h.app.changed⟩,h.count,h.deadline,?_⟩
  · exact congrArg StreamOut.nextGate h.app.gate
  · intro i hi
    simp only [FramesOut.sendCrypto,marked,AddRef.append,cryptoRef,h.app.gate,
      h.app.packet i hi,h.amount b w w' m m',h.sent]
  · simp only [FramesOut.sendCrypto,List.length_append,h.app.length,h.cryptoLength b w w' m m' x y]
  · simp only [FramesOut.sendCrypto,h.sent,h.amount b w w' m m']

theorem Same.crypto (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    Same (FramesOut.crypto (request b w m) s) (FramesOut.crypto (request b w' m') t) := by
  have len : (request b w m).crypto.length = (request b w' m').crypto.length := by
    simp [request,StreamRead.snapshot]
  unfold FramesOut.crypto
  split <;> split
  · exact h.sendCrypto b w w' m m' _ _
  · next a d => exact False.elim (d (by rw [← h.sent,← len,← h.app.gate,← h.room b w w' m m'];exact a))
  · next a d => exact False.elim (a (by rw [h.sent,len,h.app.gate,h.room b w w' m m'];exact d))
  · exact h

theorem Same.ping (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    Same (FramesOut.ping (request b w m) s) (FramesOut.ping (request b w' m') t) := by
  simp only [FramesOut.ping,h.app.gate,h.app.flags,h.room b w w' m m',
    show (request b w m).space = b.space from rfl,show (request b w' m').space = b.space from rfl]
  split
  · exact ⟨⟨rfl,h.app.pending,h.app.conn,rfl,h.app.packet,h.app.length,h.app.changed⟩,
      h.count,h.deadline,h.sent⟩
  · split
    · refine ⟨⟨rfl,h.app.pending,h.app.conn,rfl,?_,?_,h.app.changed⟩,h.count,h.deadline,h.sent⟩
      · intro i hi; simp only [marked,h.app.packet i hi]
      · simp only [List.length_append,h.app.length]
    · exact h

end Quic.FramesOut
