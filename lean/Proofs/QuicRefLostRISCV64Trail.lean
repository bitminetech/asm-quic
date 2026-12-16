import Proofs.QuicRefLostRISCV64SafeMore
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem joined {xs ys : List Event}
    (left : ∀ ev ∈ xs, allowed .linuxRV p ev)
    (right : ∀ ev ∈ ys, allowed .linuxRV p ev) :
    ∀ ev ∈ xs ++ ys, allowed .linuxRV p ev :=
  fun ev hit => (List.mem_append.mp hit).elim (left ev) (right ev)


theorem oneSafe {ev : Event} (h : allowed .linuxRV p ev) :
    ∀ item ∈ [ev], allowed .linuxRV p item := by simpa only [List.forall_mem_singleton]

theorem trail8_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail8 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail8 (buffers a) k).length ≤ 4 := by
  unfold trail8
  constructor
  · apply joined (probe8TraceSafe e)
    split
    · simp
    · simp
  · rw [List.length_append]
    have le : (probe8Trace (buffers a)).length ≤ 4 := by simp [probe8Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail7_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail7 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail7 (buffers a) k).length ≤ 8 := by
  obtain ⟨safe,len⟩ := trail8_safe e k
  unfold trail7
  constructor
  · apply joined (probe7TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe7Trace (buffers a)).length ≤ 4 := by simp [probe7Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail4_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail4 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail4 (buffers a) k).length ≤ 12 := by
  obtain ⟨safe,len⟩ := trail7_safe e k
  unfold trail4
  constructor
  · apply joined (probe4TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe4Trace (buffers a)).length ≤ 4 := by simp [probe4Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail9_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail9 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail9 (buffers a) k).length ≤ 16 := by
  obtain ⟨safe,len⟩ := trail4_safe e k
  unfold trail9
  constructor
  · apply joined (probe9TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe9Trace (buffers a)).length ≤ 4 := by simp [probe9Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail6_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail6 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail6 (buffers a) k).length ≤ 20 := by
  obtain ⟨safe,len⟩ := trail9_safe e k
  unfold trail6
  constructor
  · apply joined (probe6TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe6Trace (buffers a)).length ≤ 4 := by simp [probe6Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail5_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail5 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail5 (buffers a) k).length ≤ 24 := by
  obtain ⟨safe,len⟩ := trail6_safe e k
  unfold trail5
  constructor
  · apply joined (probe5TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe5Trace (buffers a)).length ≤ 4 := by simp [probe5Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail3_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail3 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail3 (buffers a) k).length ≤ 28 := by
  obtain ⟨safe,len⟩ := trail5_safe e k
  unfold trail3
  constructor
  · apply joined (probe3TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe3Trace (buffers a)).length ≤ 4 := by simp [probe3Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail1_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail1 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail1 (buffers a) k).length ≤ 32 := by
  obtain ⟨safe,len⟩ := trail3_safe e k
  unfold trail1
  constructor
  · apply joined (probe1TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe1Trace (buffers a)).length ≤ 4 := by simp [probe1Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem trail2_safe (e : Loaded l a) (k : UInt8) :
    (∀ ev ∈ trail2 (buffers a) k, allowed .linuxRV (buffers a) ev) ∧
      (trail2 (buffers a) k).length ≤ 36 := by
  obtain ⟨safe,len⟩ := trail1_safe e k
  unfold trail2
  constructor
  · apply joined (probe2TraceSafe e)
    split
    · simp
    · exact safe
  · rw [List.length_append]
    have le : (probe2Trace (buffers a)).length ≤ 4 := by simp [probe2Trace]
    split <;> (try simp only [List.length_nil]) <;> omega

theorem openSafe (e : Loaded l a) :
    ∀ ev ∈ openTrace (buffers a) (frameRef a) (tag a), allowed .linuxRV (buffers a) ev :=
  joined (joined (joined (firstTraceSafe e) (locateTraceSafe e)) (oneSafe (tagEventSafe e)))
    (trail2_safe e _).1

theorem prefixSafe (e : Loaded l a) :
    ∀ ev ∈ prefixTrace (buffers a) (frameRef a) (tag a), allowed .linuxRV (buffers a) ev :=
  joined (joined (openSafe e) (oneSafe (findSetupSafe e))) (oneSafe (callSafe e .find))

theorem retrySafe (e : Loaded l a) :
    ∀ ev ∈ retryTrace (buffers a) (frameRef a), allowed .linuxRV (buffers a) ev :=
  joined (joined (joined (joined (joined (selectTraceSafe e) (liveTraceSafe e))
    (offsetTraceSafe e)) (paramTraceSafe e)) (fillTraceSafe e))
    (joined (streamSetupSafe e) (oneSafe (callSafe e .stream)))

theorem pnPrefixSafe (e : Loaded l a) :
    ∀ ev ∈ pnPrefix a, allowed .linuxRV (buffers a) ev :=
  joined (openSafe e) (joined (spaceSetupSafe e) (oneSafe (callSafe e .space)))

theorem pnSuffixSafe (e : Loaded l a) :
    ∀ ev ∈ pnSuffix a, allowed .linuxRV (buffers a) ev := by
  apply joined (joined (resolveTraceSafe e) (discardTraceSafe e))
  unfold afterDiscard
  split
  · exact returnTraceSafe e
  apply joined (joined (retryReadSafe e) (earlierTraceSafe e))
  unfold afterCompare
  split
  · exact joined (rewindTraceSafe e) (cryptoExitSafe e)
  · exact returnTraceSafe e

theorem opening_bound (e : Loaded l a) :
    (openTrace (buffers a) (frameRef a) (tag a)).length ≤ 64 := by
  have len := (trail2_safe e (tag a)).2
  simp only [openTrace,firstTrace,locateTrace,List.length_append,List.length_nil,List.length_cons]
  omega

theorem pnSuffix_bound (a : Invocation) : (pnSuffix a).length ≤ 48 := by
  unfold pnSuffix afterDiscard
  split
  · simp [resolveTrace,discardTrace,returnTrace]
  unfold afterCompare
  split <;> simp [resolveTrace,discardTrace,retryRead,earlierTrace,rewindTrace,cryptoExit,returnTrace]

end Quic.RefLost.RISCV64
