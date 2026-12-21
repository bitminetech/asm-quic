import Reference.QuicFramesOut
import EthLib.Base.ByteOrder

namespace Quic.PacketBuild

/-- The frame request's initial offset is the first byte of this packet. -/
structure Request where
  frames : FramesOut.Request
  destination : List UInt8
  source : UInt64
  client : Bool
  keyPhase : UInt64
  token : List UInt8
  number : UInt64

def Request.retry (q : Request) := if q.client then q.token else []

def shortHeader (q : Request) : List UInt8 :=
  ((0x43 : UInt8) ||| (q.keyPhase.toUInt8 <<< 2)) :: q.destination

def longHeader (q : Request) : List UInt8 :=
  [if q.frames.space = 0 then 0xc3 else 0xe3,0,0,0,1,UInt8.ofNat q.destination.length] ++
    q.destination ++ [8] ++ (List.range 8).map fun i =>
      UInt8.ofBitVec (AddRef.littleEndianByte q.source.toBitVec i)

def numberBytes (q : Request) :=
  (EthLib.Base.ByteOrder.toBE 4 q.number.toNat).toList

/-- The two bytes reserved for Length are filled by the packet finisher. -/
structure Header where
  leading : List UInt8
  gap : Nat
  trailing : List UInt8
  ready : Bool

def Header.size (h : Header) := if h.ready then h.leading.length + h.gap + h.trailing.length else 0

def Header.lengthAt (h : Header) (start : Nat) :=
  if h.gap = 0 then 0 else start + h.leading.length

def header (q : Request) : Header :=
  if q.frames.space = 2 then ⟨shortHeader q,0,numberBytes q,true⟩
  else if q.frames.space = 0 then
    if fits : q.retry.length ≤ 1161 - q.frames.start - q.destination.length then
      let n := UInt64.ofNat q.retry.length
      let token := Vput.encode n (by simp [n]; omega) ++ q.retry
      ⟨longHeader q ++ token,2,numberBytes q,true⟩
    else ⟨longHeader q,0,[],false⟩
  else ⟨longHeader q,2,numberBytes q,true⟩

def word (n : Nat) (i : Nat) := AddRef.littleEndianByte (BitVec.ofNat 64 n) i

def packet (q : Request) (h : Header) : StreamOut.Packet := fun i =>
  if i < 8 then word q.frames.start i
  else if i < 16 then word h.size (i-8)
  else if 24 ≤ i ∧ i < 32 then AddRef.littleEndianByte q.number.toBitVec (i-24)
  else if 32 ≤ i ∧ i < 40 then word q.frames.space (i-32)
  else if 56 ≤ i ∧ i < 64 then word (h.lengthAt q.frames.start) (i-56)
  else 0

def prepare (q : Request) (s : FramesOut.State) (h : Header) : FramesOut.State :=
  let g := {s.app.gate with packetFlags := 0, referenceCount := 0}
  {s with app := AppFrames.initial s.app.flags s.app.pending s.app.connSent g (packet q h)}

def frameRequest (q : Request) (h : Header) :=
  {q.frames with start := q.frames.start + h.size}

structure Result where
  head : Header
  frames : FramesOut.State
  nextNumber : UInt64

def Result.record (r : Result) : StreamOut.Packet := fun i =>
  if 16 ≤ i ∧ i < 24 then word r.frames.app.wire.length (i-16)
  else r.frames.app.packet i

def reference (q : Request) (s : FramesOut.State) : Result :=
  let h := header q
  let initial := prepare q s h
  let t := if h.ready then FramesOut.reference (frameRequest q h) initial else initial
  ⟨h,t,if t.app.wire.isEmpty then q.number else q.number + 1⟩

end Quic.PacketBuild
