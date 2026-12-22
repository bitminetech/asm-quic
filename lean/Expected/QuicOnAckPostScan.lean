import Expected.QuicOnAckRecoveryState

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring)
def delayOf (q : Request) := if q.space ≠ 2 then 0 else q.delay

def measured (b : Buffers) (q : Request) (z : Evidence) (u : Bytes) :=
  (timing z (receivedAt b u)).apply b u (delayOf q)

def PostScan (b : Buffers) (q : Request) (r : Ring) (n : Nat) (x : DetectLoss.Expected.Input)
    (f : Address) (z : Evidence) (u out : Bytes) : Prop :=
  if z.flags = 0 then out = u else
  let t := measured b q z u
  if z.flags &&& 1 = 0 then out = rearmed b t else
  ∃ w, Detected b x t w ∧ out = rearmed b (validated b r n f w)

def PostStorage (p : Profile) (b : Buffers) (q : Request) (r : Ring) (x : DetectLoss.Expected.Input)
    (z : Evidence) (u : Bytes) :=
  z.flags &&& 1 ≠ 0 → r.head < r.capacity ∧ x.space = q.space.toNat ∧
    Nonempty (DetectInput p b x r (measured b q z u))

structure PostAgrees (p : Profile) (b : Buffers) (q : Request) (r : Ring) (n : Nat)
    (x y : DetectLoss.Expected.Input) (f g : Address) (z : Evidence) (u v : Bytes) : Prop where
  timingEq : timing z (receivedAt b u) = timing z (receivedAt b v)
  sample : ∀ d, timing z (receivedAt b u) = .sample d →
    sampleInput b u d (delayOf q) = sampleInput b v d (delayOf q)
  short : z.flags &&& 1 = 0 → TimerAgrees b (measured b q z u) (measured b q z v)
  detector : z.flags &&& 1 ≠ 0 → DetectorAgrees p b r x y (measured b q z u) (measured b q z v)
  recovery : z.flags &&& 1 ≠ 0 → ∀ w w', Detected b x (measured b q z u) w →
    Detected b y (measured b q z v) w' → RecoveryAgrees b r n f g w w'

end Quic.OnAck.Registered
