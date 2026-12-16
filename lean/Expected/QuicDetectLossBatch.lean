import Expected.QuicDetectLossScan
import Reference.QuicPersistentCongestion

namespace Quic.DetectLoss

def spaceId (space : Nat) : PersistentCongestion.Space :=
  if space = 0 then .initial else if space = 1 then .handshake else .application

def lostPacket (p : Packet) : PersistentCongestion.Packet :=
  ⟨spaceId p.space,BitVec.ofNat 64 p.number,BitVec.ofNat 64 p.timeSent,
    p.ackEliciting,false,true⟩

def ackPacket (p : HistoryEntry) : PersistentCongestion.Packet :=
  ⟨spaceId p.space,BitVec.ofNat 64 p.number,BitVec.ofNat 64 p.timeSent,
    false,p.acknowledged,false⟩

/-- The persistent-congestion reference needs two disjoint sets of observations.
    Endpoints come from this loss batch and ACK barriers from all three spaces. -/
def batch (history : List HistoryEntry) (lost : List Packet) :=
  lost.map lostPacket ++ (history.filter HistoryEntry.acknowledged).map ackPacket

def firstSample (first : Option Nat) : BitVec 64 :=
  match first with
  | none => PersistentCongestion.noSample
  | some t => BitVec.ofNat 64 t

end Quic.DetectLoss
