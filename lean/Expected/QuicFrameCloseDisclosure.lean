import Expected.QuicFrameCloseEffects

namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

/-- Only the public width selectors, available cursor and reason length
    are used here. Neither error code nor the triggering frame value is public. -/
def selectors (p : Profile) (b : Buffers) (m : Bytes) :=
  V3.selectors (b.args p) (fun v => (m v.toNat).toBitVec) 3 b.first

def reasonBounds (b : Buffers) (m : Bytes) : Option (Nat × Address) :=
  match V3.reference b.first (packetBytes b m) with
  | .ok ([_,_,n],next) => some (next,n)
  | _ => none

def publicDrain (p : Profile) (b : Buffers) (m : Bytes) : ConnDrain.Registered.Public :=
  let s := snapshot b m
  ⟨b.drain,⟨b.timer,b.state,b.now,b.childSP p,b.drainRet p,s.now,
    ⟨2,s.smooth,s.variance,s.maxDelay,0⟩⟩,b.peer p,s.state⟩

structure Public (p : Profile) (b : Buffers) (x y : Bytes) : Prop where
  widths : selectors p b x = selectors p b y
  reason : reasonBounds b x = reasonBounds b y
  lifecycle : (snapshot b x).state = (snapshot b y).state
  now : (snapshot b x).now = (snapshot b y).now
  smooth : (snapshot b x).smooth = (snapshot b y).smooth
  variance : (snapshot b x).variance = (snapshot b y).variance
  delay : (snapshot b x).maxDelay = (snapshot b y).maxDelay

end Quic.FrameClose.Registered
