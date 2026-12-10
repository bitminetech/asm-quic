import Proofs.Baseline
import Reference.QuicRTTSample

namespace Quic.RTTSample

def connectionSize : Nat := 0x9d8
def flagsOffset : Word := 0x48
def delayOffset : Word := 0x830
def latestOffset : Word := 0x8d0
def minimumOffset : Word := 0x8d8
def smoothedOffset : Word := 0x8e0
def varianceOffset : Word := 0x8e8
def firstOffset : Word := 0x8f0

def AlignedExtent (base : Word) (size : Nat) : Prop :=
  base.toNat % 8 = 0 ∧ (Quic.Baseline.Region.mk base size).Valid

def Apart (a : Word) (an : Nat) (b : Word) (bn : Nat) : Prop :=
  ∀ i, i < an → ∀ j, j < bn → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

def snapshot (read : Word → Word) (conn : Word) : Estimator :=
  ⟨read (conn + latestOffset), read (conn + minimumOffset), read (conn + smoothedOffset),
    read (conn + varianceOffset), read (conn + firstOffset)⟩

def confirmed (flags : Word) : Bool := flags.getLsbD 3

def minWord (a b : Word) : Word := if a.toNat < b.toNat then a else b

def cappedDelay (isConfirmed : Bool) (delay cap : Word) : Word :=
  if isConfirmed then minWord delay cap else delay

def adjustedSample (latest low delay : Word) : Word :=
  if (latest - low).toNat < delay.toNat then latest else latest - delay

def difference (a b : Word) : Word :=
  if a.toNat < b.toNat then b - a else a - b

def weighted (shift : Nat) (mask a b : Word) : Word :=
  a - (a >>> shift) + (b >>> shift) - (if (b &&& mask).toNat < (a &&& mask).toNat then 1 else 0)

/-- Address/width events are attached to the instruction that issues them. -/
abbrev TraceEvent := Word × Option (Word × Nat) × Option (Word × Nat)

def relativeAddress (base : Word) (offset : Nat) : Word :=
  base + BitVec.ofNat 64 offset

/-- Stores in their required order, preserving the first sample time on later samples. -/
def writeEstimate {M : Type} (store : M → Word → Word → M) (mem : M)
    (conn : Word) (initializing : Bool) (est : Estimator) : M :=
  let mem := store mem (conn + latestOffset) est.latest
  let mem := if initializing then store mem (conn + firstOffset) est.first else mem
  let mem := store mem (conn + minimumOffset) est.minimum
  if initializing then
    store (store mem (conn + smoothedOffset) est.smoothed) (conn + varianceOffset) est.variance
  else
    store (store mem (conn + varianceOffset) est.variance) (conn + smoothedOffset) est.smoothed

end Quic.RTTSample
