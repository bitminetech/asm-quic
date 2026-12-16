import Proofs.QuicRecordGoneX86Fold
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


theorem leadLimit (a : Invocation os) : (leadTrace a).length ≤ 64 := by
  have debit (c : Address) (enough : Bool) :
      (debitTrace (buffers a) c enough).length ≤ 12 := by
    cases enough <;> simp [debitTrace]
  have flight : (flightTrace a).length ≤ 24 := by
    unfold flightTrace
    rw [List.length_append,List.length_append]
    split
    · have bound := debit (connection a) (decide (sent a ≤ due a))
      simp only [inFlightTrace,elicitingTrace,List.length_cons,List.length_nil]
      omega
    · simp [inFlightTrace,elicitingTrace]
  simp only [leadTrace,List.length_append,firstTrace,locateTrace,clearTrace,List.length_cons,List.length_nil]
  omega

theorem startLimit (a : Invocation os) : (startLog a).count ≤ 128 := by
  have pre := leadLimit a
  have helper : (pnTrace a).length ≤ 7 := by
    cases os <;> simp [pnTrace,Space.Registered.trace,OS.profile,StreamDropRx.X86_64.OS.profile]
  have count (c : Address) (test : Bool) :
      (countTrace (buffers a) c test).length ≤ 12 := by
    cases test <;> simp [countTrace]
  have bounded := count (countPtr a) (decide (pending a = 0))
  unfold startLog
  dsimp only
  split <;> simp only [PrefixLog.count,List.length_append,initTrace,numberSetup,offsetSetup,
    spaceSetup,List.length_nil,List.length_cons] <;> omega

theorem exitLimit (p : Buffers) : (exitTrace p).length ≤ 32 := by
  simp [exitTrace,testTrace,returnTrace]

end Quic.RecordGone.X86_64