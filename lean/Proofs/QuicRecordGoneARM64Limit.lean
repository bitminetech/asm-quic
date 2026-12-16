import Proofs.QuicRecordGoneARM64Fold
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


theorem leadLimit (a : Invocation os) : (leadTrace a).length ≤ 64 := by
  have debit (c : Address) :
      (debitTrace (buffers a) c).length ≤ 12 := by
    simp [debitTrace]
  have flight : (flightTrace a).length ≤ 24 := by
    unfold flightTrace
    rw [List.length_append,List.length_append]
    split
    · have bound := debit (connection a)
      simp only [inFlightTrace,elicitingTrace,List.length_cons,List.length_nil]
      omega
    · simp [inFlightTrace,elicitingTrace]
  simp only [leadTrace,List.length_append,firstTrace,locateTrace,clearTrace,List.length_cons,List.length_nil]
  omega

theorem startLimit (a : Invocation os) : (startLog a).count ≤ 128 := by
  have pre := leadLimit a
  have helper : (pnTrace a).length ≤ 7 := by
    cases os <;> simp [pnTrace,Space.Registered.trace,OS.profile,StreamDropRx.ARM64.OS.profile]
  have count (c : Address) :
      (countTrace (buffers a) c).length ≤ 12 := by
    simp [countTrace]
  have bounded := count (countPtr a)
  unfold startLog
  dsimp only
  split <;> simp only [PrefixLog.count,List.length_append,initTrace,
    spaceSetup,List.length_nil,List.length_cons] <;> omega

theorem exitLimit (p : Buffers) : (exitTrace p).length ≤ 32 := by
  simp [exitTrace,testTrace,returnTrace]

end Quic.RecordGone.ARM64