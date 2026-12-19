import Expected.QuicOnLossTimerOutcome
import Expected.QuicDetectLossPublic

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer (Space spaceBase)
open Quic.DetectLoss.Registered (Ring)
open Quic.DetectLoss.Expected (Input)

/-- Observations of the timer child use only its documented public words. -/
def timerPublic (b : Buffers) (m n : Bytes) :=
  ∀ v ∈ b.clock :: SetLossTimer.RFC9002.readSlots b.connection, atWord m v = atWord n v

structure Control (b d : Buffers) (m n : Bytes) : Prop where
  buffers : b = d
  recovery : recoveryInputs b m = recoveryInputs d n
  handshake : atWord m (spaceBase b.connection .handshake) = atWord n (spaceBase d.connection .handshake)
  count : atWord m (backoffAddr b) = atWord n (backoffAddr d)

/-- Quantify over all representations of the same input arena. Neither the
    stack contents nor the registers used to call the detector are public. -/
structure Represents (p : Profile) (b : Buffers) (m : Bytes) (x : Input) (r : Ring)
    {u : Bytes} {buf : DetectLoss.Registered.Buffers} (k : DetectLoss.Registered.Input u buf) : Prop where
  storage : buf = detector p b
  config : k.x = x
  ring : k.ring = r
  connection : k.c = b.conn
  arena : RecordGone.Same b.extent (nodeData b u) (nodeData b m)

/-- All disclosures are reference-level control data. The detector's own
    disclosure relation covers retirement and both congestion decisions.
    Only live bits of allocated records enter the trim test. -/
structure LossPublic (p : Profile) (b d : Buffers) (m n : Bytes)
    (x y : Input) (r w : Ring) : Prop where
  detectorInputs : ∀ {u v buf buf'} {k : DetectLoss.Registered.Input u buf}
    {l : DetectLoss.Registered.Input v buf'}, Represents p b m x r k → Represents p d n y w l →
    DetectLoss.Registered.Agrees p k l
  base : r.base = w.base
  capacity : r.capacity = w.capacity
  head : r.head = w.head
  number : x.occupied.length = y.occupied.length
  live : ∀ u v, afterDetection b m x r u → afterDetection d n y w v →
    ∀ i < r.capacity, recordLive b r u i = recordLive d w v i
  timer : ∀ u v, afterDetection b m x r u → afterDetection d n y w v →
    timerPublic b (trimmedState b r x.occupied.length u) (trimmedState d w y.occupied.length v)

def branchPublic (p : Profile) (b d : Buffers) (m n : Bytes)
    (key other : Space → SentRing → CryptoUnacked.Public) : Work → Work → Prop
  | .loss q x r, .loss f y w => q = f ∧ LossPublic p b d m n x y r w
  | .probe q r, .probe f w => q = f ∧ (q ≠ .application → key q r = other f w) ∧
      timerPublic b (probed b m q r) (probed d n f w)
  | _, _ => False

end Quic.OnLossTimer.Registered
