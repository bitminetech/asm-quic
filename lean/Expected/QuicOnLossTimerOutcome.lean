import Expected.QuicOnLossTimerSentRing
import Expected.QuicOnLossTimerTrim

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes readLE)
open Quic.SetLossTimer (Space spaceBase)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring)

/-- The description decodes occupied slots and the resource requirements of
    the branch selected by the portable recovery state. It is not an ISA input. -/
inductive Work where
  | loss (q : Space) (x : DetectLoss.Expected.Input) (ring : Ring)
  | probe (q : Space) (sent : SentRing)

def Work.branch : Work → Expiry
  | .loss q _ _ => .loss q
  | .probe q _ => .probe q

def recoveryInputs (b : Buffers) (m : Bytes) :=
  SetLossTimer.RFC9002.inputsAt (atWord m) b.connection b.clock

def reason (b : Buffers) (m : Bytes) :=
  expiry (recoveryInputs b m).recovery (atWord m (spaceBase b.connection .handshake))

def requirementsFor (p : Profile) (b : Buffers) (m : Bytes) : Work → Prop
  | .loss q x r => Nonempty (LossInput p b q x r m)
  | .probe q r => q ≠ .application → SentInput b m q r

structure Available (p : Profile) (b : Buffers) (m : Bytes) (job : Work) : Prop where
  offset : readLE m b.request.toNat 8 = b.conn
  selected : reason b m = job.branch
  resources : requirementsFor p b m job

def afterTimer (b : Buffers) (m : Bytes) :=
  storeWord m (b.connection + 2304) (rearm (recoveryInputs b m))

def Matches (b : Buffers) (m n : Bytes) :=
  ∀ v, b.input.Contains v ∨ b.arena.Contains v → m v.toNat = n v.toNat

def afterDetection (b : Buffers) (m : Bytes) (x : DetectLoss.Expected.Input) (r : Ring)
    (out : Bytes) : Prop :=
  DetectLoss.Registered.Effect b.extent b.conn x (nodeData b m) (nodeData b out) ∧
  RingShape b r x.occupied.length (nodeData b out)

/-- Loss detection is relational because the stream retirement child uses an
    owned heap. The same intermediate arena feeds both trim and timer selection. -/
def transitions (b : Buffers) (m out : Bytes) : Work → Prop
  | .loss _ x r => ∃ u, afterDetection b m x r u ∧
      Matches b out (afterTimer b (trimmedState b r x.occupied.length u))
  | .probe q r => Matches b out (afterTimer b (probed b m q r))

def outcome (b : Buffers) (m out : Bytes) (job : Work) :=
  reason b m = job.branch ∧ transitions b m out job

end Quic.OnLossTimer.Registered
