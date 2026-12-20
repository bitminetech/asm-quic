import Proofs.QuicStreamOutRetryNext
import Proofs.QuicStreamOutDataStart

namespace Quic.StreamOut
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

theorem Same.control {s t : State} (h : Same s t) (q : Source) (c : Control) :
    Same (StreamOut.control q s c) (StreamOut.control q t c) := by
  rw [control_action,control_action]
  simp only [State.room,h.flags,h.gate,h.length]
  cases c.action t.flags (q.room-t.wire.length) t.gate with
  | skip => exact h
  | clear =>
    exact ⟨by simp only [State.clear,h.flags],h.losses,h.sent,h.conn,h.gate,h.packet,h.length⟩
  | gate =>
    refine ⟨by simp only [emitControl,State.clear,h.flags],h.losses,h.sent,h.conn,
      congrArg nextGate h.gate,?_,?_⟩
    · intro i hi
      simp only [emitControl,controlPacket,StreamRef.packetByte,AddRef.append,h.gate,h.packet i hi]
    · simp only [emitControl,List.length_append,h.length]

namespace Registered
variable {b : Buffers} {m t : Bytes} {p : Profile}

def afterControls (b : Buffers) (m : Bytes) := controls b.q (startState b m)
def finalState (b : Buffers) (m : Bytes) := outcome b (wordAt m) (byteView m)

theorem afterControls_same (packet : ∀ i < 160, packetAt b (byteView m) i = packetAt b (byteView t) i) :
    Same (afterControls b m) (afterControls b t) := by
  have init : Same (startState b m) (startState b t) := ⟨rfl,rfl,rfl,rfl,rfl,packet,rfl⟩
  exact ((init.control b.q .reset).control b.q .stop).control b.q .credit

theorem afterControls_valid (g : Geometry p b) (m : Bytes) : ValidLoss b (afterControls b m) := by
  rw [ValidLoss,afterControls,controlsLosses]
  exact ⟨g.count,g.ranges,g.ordered⟩

theorem finalState_eq (b : Buffers) (m : Bytes) :
    finalState b m =
      if (afterControls b m).has 2048 then afterControls b m
      else resend b.q (originalView b m) (afterControls b m) (afterControls b m).losses.count := by
  unfold afterControls
  rw [controlsLosses]
  rfl

end Registered
end Quic.StreamOut
