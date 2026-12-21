import Reference.QuicOnAckReceipts
import Reference.QuicRecordGone

namespace Quic.OnAck.Receipt

def packetSpace (r : Receipt) := (r.info >>> 16) &&& 255

def packet (r : Receipt) : SentPacket :=
  ⟨⟨RecordGone.packetSpace r.info.toNat,r.number.toNat,r.time.toNat,
    RecordGone.flag r.info.toNat 2,RecordGone.flag r.info.toNat 1⟩,r.info.toNat % 65536⟩

def occupied (r : Receipt) : Bool := RecordGone.flag r.info.toNat 0

def newly (r : Receipt) (space : Word) (rs : List Range) :=
  if r.info &&& 16777216 = 0 then false
  else if r.packetSpace ≠ space then false
  else rs.any (·.contains r.number.toNat)

def noticed (r : Receipt) (e : Evidence) :=
  if (r.info >>> 24) &&& 2 = 0 then e.add 1 else (e.add 1).add 2

def acknowledged (r : Receipt) (largest : Word) (e : Evidence) :=
  if r.number = largest then (r.noticed e).remember r.time else r.noticed e

def markedInfo (r : Receipt) :=
  if r.info &&& 67108864 = 0 then r.info else r.info ||| 134217728

end Quic.OnAck.Receipt
