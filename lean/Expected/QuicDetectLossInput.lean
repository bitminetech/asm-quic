import Expected.QuicDetectLossEffect

namespace Quic.DetectLoss.Registered

open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)
open Quic.RecordGone (Inside)

structure Ring where
  base : Nat
  head : Nat
  capacity : Nat
  historyBase : Nat
  historyCapacity : Nat

def Ring.trailer (r : Ring) := r.base + 128*r.capacity
def Ring.slot (r : Ring) (i : Nat) := r.base + 128*((r.head+i) % r.capacity)

def slotData (m : Bytes) (s : Expected.Slot) :=
  let info := (readWord m (s.offset+16)).toNat
  match s.live with
  | none => RecordGone.flag info 0 = false
  | some packet =>
    RecordGone.flag info 0 = true ∧
    packet.number = (readWord m s.offset).toNat ∧
    packet.timeSent = (readWord m (s.offset+8)).toNat ∧
    packet.space = RecordGone.packetSpace info ∧ packet.space < 3 ∧
    packet.inFlight = RecordGone.flag info 2 ∧
    packet.ackEliciting = RecordGone.flag info 1 ∧
    s.frameCount = RecordGone.frameCount info ∧ s.frameCount ≤ 6

def ackData (m : Bytes) (off : Nat) (row : HistoryEntry) :=
  let info := (readWord m (off+16)).toNat
  row.number = (readWord m off).toNat ∧ row.timeSent = (readWord m (off+8)).toNat ∧
  row.space = info % 4 ∧ row.space < 3 ∧ row.acknowledged = (info / 4 % 2 == 1)

structure Trailer (size : Nat) (r : Ring) (m : Bytes) (x : Expected.Input) : Prop where
  fits : Inside size r.trailer 24
  base : (readWord m r.trailer).toNat = r.historyBase
  capacity : (readWord m (r.trailer+8)).toNat = r.historyCapacity
  count : (readWord m (r.trailer+16)).toNat = x.history.length
  bounded : x.history.length ≤ r.historyCapacity
  storage : Inside size r.historyBase (24*r.historyCapacity)
  entries : ∀ {i row}, x.history[i]? = some row → ackData m (r.historyBase+24*i) row

structure Occupied (size c : Nat) (r : Ring) (m : Bytes) (x : Expected.Input) : Prop where
  base : (readWord m (c+2192)).toNat = r.base
  capacity : (readWord m (c+2200)).toNat = r.capacity
  head : (readWord m (c+2208)).toNat = r.head
  bound : r.capacity ≤ 131071
  first : r.head < r.capacity
  count : x.occupied.length ≤ r.capacity
  allocated : 0 < r.base
  fits : Inside size r.base (128*r.capacity)
  afterTable : c+2520 ≤ r.base
  slots : ∀ {i s}, x.occupied[i]? = some s → s.offset = r.slot i ∧ slotData m s
  trailer : Trailer size r m x
  separate : 0 < r.historyCapacity → c+2520 ≤ r.historyBase ∧
    (r.trailer+24 ≤ r.historyBase ∨ r.historyBase+24*r.historyCapacity ≤ r.base)

def optional (w : BitVec 64) : Option Nat :=
  if w.toNat = timerNone then none else some w.toNat

structure Snapshot (size c : Nat) (r : Ring) (m : Bytes) (x : Expected.Input) : Prop where
  largest : optional (readWord m (c+RecordGone.spaceOffset x.space+16)) = x.largestAcked
  now : (readWord m 208).toNat = x.now
  finite : x.now < timerNone
  latest : (readWord m (c+2256)).toNat = x.latestRTT
  smooth : (readWord m (c+2272)).toNat = x.smoothedRTT
  first : optional (readWord m (c+2288)) = x.firstRTT
  count : (readWord m (c+2216)).toNat = x.occupied.length
  nonempty : x.occupied ≠ [] → Occupied size c r m x
  ordered : (x.occupied.filterMap Expected.Slot.live).Pairwise (fun a b => a.timeSent ≤ b.timeSent)
  history : x.history.Pairwise (fun a b => a.timeSent ≤ b.timeSent)

/-- Permissions for a loss callback refer to the mathematical state at its
    position in the reference scan. They carry only portable heap, stream
    and queue data, independent of any instruction or execution witness. -/
structure Handler (p : Buffers) (c : Nat) (slot : Expected.Slot) (m : Bytes) where
  frame : ∀ {arg i freed u f}, RecordGone.request arg = ⟨c,slot.offset,false⟩ →
    RecordGone.Progress p.extent m arg i freed u →
    (RecordGone.frameCalls m ⟨c,slot.offset,false⟩)[i]? = some f →
    ∀ b : RecordGone.Registered.Buffers, b.state = p.state → b.extent = p.extent →
      RecordGone.Registered.FrameData b u f
  resident : ∀ {arg i freed u f} (req : RecordGone.request arg = ⟨c,slot.offset,false⟩)
    (prev : RecordGone.Progress p.extent m arg i freed u)
    (atIndex : (RecordGone.frameCalls m ⟨c,slot.offset,false⟩)[i]? = some f)
    (b : RecordGone.Registered.Buffers) (st : b.state = p.state) (sz : b.extent = p.extent),
    (frame req prev atIndex b st sz).layout.heapOffset ≤ slot.offset

structure Input (mem : Bytes) (p : Buffers) where
  x : Expected.Input
  ring : Ring
  c : Nat
  conn : connectionOffset (requestBytes mem p) = c
  space : (readWord (requestBytes mem p) 8).toNat = x.space
  header : Inside p.extent 0 928
  size : (readWord (stateBytes mem p) 0).toNat = p.extent
  full : Inside p.extent c 2520
  table : Inside p.extent (readWord (stateBytes mem p) 912).toNat
    (2520*(readWord (stateBytes mem p) 920).toNat)
  index : ∃ i < (readWord (stateBytes mem p) 920).toNat,
    c = (readWord (stateBytes mem p) 912).toNat + 2520*i
  afterHeader : 928 ≤ c
  live : RecordGone.readLE (stateBytes mem p) (c+4) 4 = 1
  data : x.space ≤ 2 → Snapshot p.extent c ring (stateBytes mem p) x
  handler : ∀ {i m slot}, x.space ≤ 2 → Progress p.extent c x (stateBytes mem p) i m →
    x.occupied[i]? = some slot → retireSlot x slot = true → Handler p c slot m

end Quic.DetectLoss.Registered
