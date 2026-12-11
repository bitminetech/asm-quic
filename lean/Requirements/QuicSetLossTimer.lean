import Requirements.QuicPTOPeriod
import Reference.QuicSetLossTimer
import Reference.QuicSpace

namespace Quic.SetLossTimer

open Quic.PTOPeriod (connectionSize smoothOffset varianceOffset delayOffset countOffset extent apart)

def stateOffset : Word := 8
def roleOffset : Word := 16
def flagsOffset : Word := 72
def lossTimerOffset : Word := 2304
def spaceLossOffset : Word := 56
def spaceFlightOffset : Word := 488
def spaceSentOffset : Word := 64

def Space.layout : Space → Quic.Space.PacketNumberSpace
  | .initial => .initial
  | .handshake => .handshake
  | .application => .applicationData

def spaceBase (conn : Word) (space : Space) : Word :=
  conn + BitVec.ofNat 64 (Quic.Space.offset space.layout)

def recovery (readWord : Word → Word) (conn clock : Word) : Recovery where
  space := fun s =>
    let base := spaceBase conn s
    ⟨readWord (base + spaceLossOffset), readWord (base + spaceFlightOffset),
      readWord (base + spaceSentOffset)⟩
  state := readWord (conn + stateOffset)
  role := readWord (conn + roleOffset)
  flags := readWord (conn + flagsOffset)
  now := readWord clock
  smooth := readWord (conn + smoothOffset)
  variance := readWord (conn + varianceOffset)
  delay := readWord (conn + delayOffset)
  backoff := readWord (conn + countOffset)

def connectionReadSlots (conn : Word) : List Word :=
  let perSpace := fun s =>
    let b := spaceBase conn s
    [b + spaceLossOffset, b + spaceFlightOffset, b + spaceSentOffset]
  ([Space.initial, .handshake, .application].flatMap perSpace) ++
    [conn + stateOffset, conn + roleOffset, conn + flagsOffset, conn + smoothOffset,
      conn + varianceOffset, conn + delayOffset, conn + countOffset]

/-- The caller supplies stable borrows and byte permissions. The connection
record's extent is independent of its contents. -/
structure BufferLease (conn clock : Word) where
  readable : Word → Prop
  exclusivelyWritable : Word → Prop
  connExtent : extent conn connectionSize
  clockExtent : extent clock 8
  separate : apart conn connectionSize clock 8
  reads : ∀ p ∈ clock :: connectionReadSlots conn, ∀ i < 8,
    readable (p + BitVec.ofNat 64 i)
  writeTimer : ∀ i < 8, exclusivelyWritable (conn + lossTimerOffset + BitVec.ofNat 64 i)

end Quic.SetLossTimer
