import Expected.QuicRecordGoneKids
import Expected.QuicRefAckedPublic
import Expected.QuicRefLostPublic

namespace Quic.RecordGone.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.RangesAdd (readWord)

structure Header where
  buffers : Buffers
  conn : Address
  record : Address
  ack : Bool
  flight : Bool
  enough : Bool
  elicit : Bool
  space : Address
  empty : Bool
  count : Nat

def header (mem : Bytes) (p : Buffers) : Header :=
  let m := stateBytes mem p
  let r := request (requestBytes mem p)
  let v := info m r
  ⟨p,p.state + readWord mem p.request.toNat,p.state + readWord mem (p.request.toNat+8),
    r.acknowledged,flag v 2,decide (readWord m (r.record+16) &&& 0xffff ≤ readWord m (flightOffset r)),
    flag v 1,pnIndex mem p,decide (readWord m (elicitingOffset r v) = 0),
    (frameCalls m r).length⟩

inductive FrameKey where
  | ack (key : RefAcked.Registered.Public)
  | loss (key : RefLost.Registered.Public)

def ackLayout (pr : Profile) (p : Buffers) : RefAcked.Registered.Buffers :=
  ⟨p.entry + BitVec.ofNat 64 (Site.ack.target pr),p.state,p.arg pr,p.childSP pr,
    p.entry + BitVec.ofNat 64 (Site.ack.resume pr),p.extent⟩

def lossLayout (pr : Profile) (p : Buffers) : RefLost.Registered.Buffers :=
  ⟨p.entry + BitVec.ofNat 64 (Site.loss.target pr),p.state,p.arg pr,p.childSP pr,
    p.entry + BitVec.ofNat 64 (Site.loss.resume pr),p.extent⟩

/-- The public input to each handler is taken at its position in the reference
    fold. No machine execution, trace, or return value enters this definition. -/
inductive KeyAt (pr : Profile) (mem : Bytes) (p : Buffers) (i : Nat) : FrameKey → Prop where
  | ack {orig q f old} (b : RefAcked.Registered.Input orig q)
      (layout : q = ackLayout pr p)
      (prev : Progress p.extent (stateBytes mem p) (requestBytes mem p) i old
        (RefAcked.Registered.stateBytes orig q))
      (idx : (frameCalls (stateBytes mem p) (request (requestBytes mem p)))[i]? = some f)
      (mode : f.acknowledged = true)
      (word : RefAcked.Registered.refOffset orig q = BitVec.ofNat 64 f.reference) :
      KeyAt pr mem p i (.ack (RefAcked.Registered.publicKey pr b))
  | loss {orig q f old} (b : RefLost.Registered.Input orig q)
      (layout : q = lossLayout pr p)
      (prev : Progress p.extent (stateBytes mem p) (requestBytes mem p) i old
        (RefLost.Registered.stateBytes orig q))
      (idx : (frameCalls (stateBytes mem p) (request (requestBytes mem p)))[i]? = some f)
      (mode : f.acknowledged = false)
      (word : RefLost.Registered.request orig q = f.lost) :
      KeyAt pr mem p i (.loss (RefLost.Registered.publicKey pr b))

/-- Compare the wrapper's public fields and the two handlers' declared
    projections at each corresponding reference prefix. -/
structure Agrees (pr : Profile) (m : Bytes) (p : Buffers) (u : Bytes) (q : Buffers) : Prop where
  head : header m p = header u q
  frames : ∀ i k j, KeyAt pr m p i k → KeyAt pr u q i j → k = j

end Quic.RecordGone.Registered