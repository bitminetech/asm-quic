import Requirements.QuicSetLossTimer
import Reference.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002

def receiveOffset : Word := 0x930
def transmitOffset : Word := 0x938
def handshakeAckOffset : Word := 16

def inputsAt (readWord : Word → Word) (conn clock : Word) : Inputs :=
  ⟨recovery readWord conn clock, readWord (conn + receiveOffset),
    readWord (conn + transmitOffset), readWord (spaceBase conn .handshake + handshakeAckOffset)⟩

def readSlots (conn : Word) : List Word :=
  connectionReadSlots conn ++
    [conn + receiveOffset, conn + transmitOffset, spaceBase conn .handshake + handshakeAckOffset]

/-- Public recovery/clocks must stay stable through the call. The sender and
receiver supply committed path byte counters and the ACK parser supplies the
largest accepted Handshake ACK. The timer owns its output exclusively. -/
structure BufferLease (conn clock : Word) extends Quic.SetLossTimer.BufferLease conn clock where
  readsRFC : ∀ p ∈ readSlots conn, ∀ i < 8, readable (p + BitVec.ofNat 64 i)

end Quic.SetLossTimer.RFC9002
