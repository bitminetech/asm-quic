import Reference.QuicRecordGone

namespace Quic.RecordGone

def Inside (size offset width : Nat) : Prop :=
  offset % 8 = 0 ∧ offset + width ≤ size

/-- The ring slot is occupied and live. Higher layers establish the complete
node invariant, including the reachable frame, stream and heap permissions. -/
def Entry (state input : Bytes) (stateSize : Nat) : Prop :=
  let req := request input
  let connTable := readLE state 912 8
  let connCount := readLE state 920 8
  let ring := readLE state (req.connection + 2192) 8
  let capacity := readLE state (req.connection + 2200) 8
  let head := readLE state (req.connection + 2208) 8
  let count := readLE state (req.connection + 2216) 8
  let packedInfo := info state req
  readLE state 0 8 = stateSize ∧
  Inside stateSize 0 928 ∧
  Inside stateSize connTable (2520 * connCount) ∧
  Inside stateSize req.connection 2520 ∧
  (∃ slot < connCount, req.connection = connTable + 2520 * slot) ∧
  readLE state (req.connection + 4) 4 = 1 ∧
  Inside stateSize ring (128 * capacity) ∧
  Inside stateSize req.record 128 ∧
  ring ≠ 0 ∧ 0 < capacity ∧ head < capacity ∧ count ≤ capacity ∧
  (∃ index < count, req.record = ring + 128 * ((head + index) % capacity)) ∧
  (req.connection + 2520 ≤ ring ∨ ring + capacity * 128 ≤ req.connection) ∧
  readLE input 16 8 ≤ 1 ∧ flag packedInfo 0 = true ∧ packetSpace packedInfo < 3 ∧
  frameCount packedInfo ≤ 6

def ExpectedFrameAt (state : Bytes) (req : Request) (index : Nat) (call : FrameCall) : Prop :=
  call.connection = req.connection ∧ call.space = packetSpace (info state req) ∧
  call.reference = req.record + 24 + 16 * index ∧ call.acknowledged = req.acknowledged

end Quic.RecordGone
