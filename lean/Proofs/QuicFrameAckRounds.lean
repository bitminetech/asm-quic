import Proofs.QuicFrameAckSegment
import Proofs.QuicFrameAckScope

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {wire : Wire}
    {i : Nat} {k : ReadKind} {xs ys : Slots}

structure Filled (p : Profile) (b : Buffers) (m t : Bytes) (xs ys : Slots)
    (k : ReadKind) (wire : Wire) (i : Nat) : Prop where
  bank : Working p b m t xs ys
  apart : ∀ j ∈ xs.map Prod.fst, sharedOffset p + capacity k ≤ j ∨ j+8 ≤ sharedOffset p
  stored : ∀ j (hj : j < (window k wire).length), j < i →
    t (arg p b j).toNat = (window k wire)[j]

theorem Filled.complete (h : Filled p b m t xs ys k wire (window k wire).length) :
    TPRead.Stores (byte t) (b.slot p) (window k wire) := by
  intro j hj
  exact congrArg UInt8.toBitVec (h.stored j hj hj)

theorem Filled.step (h : Filled p b m t xs ys k wire i) (g : Geometry p b)
    (hi : i < (window k wire).length)
    (store : ∀ v : Address, u v.toNat =
      if v = relativeAddress (b.slot p) i then (window k wire)[i] else t v.toNat) :
    Filled p b m u xs ys k wire (i+1) := by
  have cap : i < capacity k := by simp only [window,List.length_take] at hi; omega
  have small := window_le k wire
  have hit : (Region.mk (b.slot p) (capacity k)).Contains (arg p b i) := by
    simp only [Region.Contains,g.argNat (show i ≤ 40 by omega)]
    omega
  refine ⟨h.bank.stackChange g (d := sharedOffset p) (n := capacity k)
    (by cases k <;> cases p <;> decide) (by cases k <;> decide) ?_ h.apart,h.apart,?_⟩
  · intro v hv
    rw [store,if_neg (show v ≠ relativeAddress (b.slot p) i from fun eq => hv (eq.symm ▸ hit))]
  · intro j hj lt
    by_cases eq : j = i
    · subst j
      rw [store,if_pos (show arg p b i = relativeAddress (b.slot p) i from rfl)]
    · have diff : arg p b j ≠ arg p b i := by
        intro same
        have := congrArg BitVec.toNat same
        rw [g.argNat (show j ≤ 40 by omega),g.argNat (show i ≤ 40 by omega)] at this
        omega
      rw [store,if_neg (show arg p b j ≠ relativeAddress (b.slot p) i from diff),h.stored j hj (by omega)]

theorem Geometry.slotByte (g : Geometry p b) (hi : i < (window k wire).length) :
    Writable p b (relativeAddress (b.slot p) i) := by
  simpa using g.writeByte (g.byteAccess hi) (i := 0) (by decide)

/-- Each round consumes one byte from the segment and places it at the
    same offset in the slot. The log does not include the byte's value. -/
def copyLog (step : Nat → List Event) (start : Nat) : Nat → List Event
  | 0 => []
  | n+1 => step start ++ copyLog step (start+1) n

theorem copyLog_length (step : Nat → List Event) {k : Nat} (len : ∀ j, (step j).length = k)
    (i n : Nat) : (copyLog step i n).length = n * k := by
  induction n generalizing i with
  | zero => simp [copyLog]
  | succ n ih => rw [copyLog,List.length_append,len,ih,Nat.succ_mul,Nat.add_comm]

theorem rounds {S : Type} {cpu : Engine S} {c : Children S}
    (step : Nat → List Event) (invariant : Nat → S → Prop) (limit : Nat)
    (one : ∀ i < limit, ∀ s, invariant i s →
      ∃ t, Route cpu p b c ((step i).map Observation.step) s t ∧ invariant (i+1) t)
    (n : Nat) {s : S} (h : invariant i s) (len : i+n = limit) :
    ∃ t, Route cpu p b c ((copyLog step i n).map Observation.step) s t ∧ invariant limit t := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at len
    subst i
    exact ⟨s,.block (.nil s) Scoped.empty,h⟩
  | succ n ih =>
    obtain ⟨u,r,f⟩ := one i (by omega) s h
    obtain ⟨t,rs,done⟩ := ih f (by omega)
    rw [copyLog,List.map_append]
    exact ⟨t,.append r rs,done⟩

theorem rounds_run {S : Type} {cpu : Engine S} {c : Children S}
    (step : Nat → List Event) (invariant : Nat → S → Prop) (n : Nat)
    (one : ∀ i < n, ∀ s, invariant i s →
      ∃ t, Route cpu p b c ((step i).map Observation.step) s t ∧ invariant (i+1) t)
    {s : S} (start : invariant 0 s) :
    ∃ t, Route cpu p b c ((copyLog step 0 n).map Observation.step) s t ∧ invariant n t :=
  rounds step invariant n one n start (Nat.zero_add _)

end Quic.FrameAck.Registered
