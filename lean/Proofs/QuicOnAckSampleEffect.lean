import Proofs.QuicOnAckSampleLink
import Proofs.QuicOnAckRows
import Proofs.QuicOnAckMaximum

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written)
open Quic.RTTSample (Estimator confirmed flagsOffset delayOffset transition writeEstimate unset
  latestOffset firstOffset minimumOffset smoothedOffset varianceOffset)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

structure SampleInput where
  prior : Estimator
  handshake : Bool
  cap : Address
  latest : Address
  delay : Address
  now : Address

def sampleInput (b : Buffers) (m : Bytes) (v w : Address) : SampleInput :=
  ⟨RTTSample.snapshot (wordAt m) b.connection,confirmed (wordAt m (b.connection+flagsOffset)),
    wordAt m (b.connection+delayOffset),v,w,receivedAt b m⟩

def SampleInput.result (x : SampleInput) :=
  transition x.prior x.handshake x.cap x.latest x.delay x.now

def sampleEffect (b : Buffers) (m : Bytes) (v w : Address) :=
  let x := sampleInput b m v w
  writeEstimate written m b.connection (decide (x.prior.first = unset)) x.result

def EstimateField (d : Address) : Prop :=
  d = latestOffset ∨ d = firstOffset ∨ d = minimumOffset ∨ d = smoothedOffset ∨ d = varianceOffset

variable {p : Profile} {b : Buffers} {m : Bytes} {v w : Address} {slots : List (Nat × Address)}

theorem Geometry.estimateHit (g : Geometry p b) {d : Address} (ok : EstimateField d) :
    inside b.state (b.connection+d) 8 := by
  rcases ok with rfl|rfl|rfl|rfl|rfl
  · exact g.connHit (d := 2256) (by decide) (by decide)
  · exact g.connHit (d := 2288) (by decide) (by decide)
  · exact g.connHit (d := 2264) (by decide) (by decide)
  · exact g.connHit (d := 2272) (by decide) (by decide)
  · exact g.connHit (d := 2280) (by decide) (by decide)

theorem estimateLift {M : Type} (write : M → Address → Address → M) (rel : M → Bytes → Prop)
    (base : Address) (store : ∀ {s m}, rel s m → ∀ d, EstimateField d → ∀ w,
      rel (write s (base+d) w) (written m (base+d) w))
    {s : M} (init : rel s m) (first : Bool) (x : Estimator) :
    rel (writeEstimate write s base first x) (writeEstimate written m base first x) := by
  have latest := store init _ (.inl rfl) x.latest
  have low := fun {s m} (h : rel s m) => store h minimumOffset (.inr (.inr (.inl rfl))) x.minimum
  have smooth := fun {s m} (h : rel s m) => store h smoothedOffset (.inr (.inr (.inr (.inl rfl)))) x.smoothed
  have variance := fun {s m} (h : rel s m) => store h varianceOffset (.inr (.inr (.inr (.inr rfl)))) x.variance
  cases first <;> simp only [writeEstimate,Bool.false_eq_true,↓reduceIte]
  · exact smooth (variance (low latest))
  · exact variance (smooth (low (store latest _ (.inr (.inl rfl)) x.first)))

theorem sampleReads (g : Geometry p b) {t : Bytes}
    (bank : Installed p b m t (sampleSlots p v w slots)) (read : Address → Address)
    (eq : ∀ a, (Region.mk a 8).Valid → read a = wordAt t a) :
    SampleInput.mk (RTTSample.snapshot read b.connection) (confirmed (read (b.connection+flagsOffset)))
      (read (b.connection+delayOffset)) (read (latestPtr p b)) (read (delayPtr p b)) (read b.clock) =
      sampleInput b m v w := by
  have field (a) (hit : inside b.state a 8) := (eq a
    (Quic.StreamFree.Registered.subvalid g.state hit)).trans (bank.stateWord g hit)
  have sample : read (latestPtr p b) = v :=
    (eq _ g.sampleLatest.2).trans (bank.value _ _ (.tail _ (.head _)))
  have due : read (delayPtr p b) = w :=
    (eq _ g.sampleDelay.2).trans (bank.value _ _ (.head _))
  unfold sampleInput RTTSample.snapshot receivedAt
  rw [sample,due,field _ g.clockAccess]
  rw [field (b.connection+RTTSample.latestOffset) (g.connHit (d := 2256) (by decide) (by decide))]
  rw [field (b.connection+RTTSample.minimumOffset) (g.connHit (d := 2264) (by decide) (by decide))]
  rw [field (b.connection+RTTSample.smoothedOffset) (g.connHit (d := 2272) (by decide) (by decide))]
  rw [field (b.connection+RTTSample.varianceOffset) (g.connHit (d := 2280) (by decide) (by decide))]
  rw [field (b.connection+RTTSample.firstOffset) (g.connHit (d := 2288) (by decide) (by decide))]
  rw [field (b.connection+RTTSample.flagsOffset) (g.connHit (d := 72) (by decide) (by decide))]
  rw [field (b.connection+RTTSample.delayOffset) (g.connHit (d := 2096) (by decide) (by decide))]

end Quic.OnAck.Registered
