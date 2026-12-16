import Proofs.QuicRecordGoneRISCV64Fold
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


theorem leadLimit (a : Invocation) : (leadTrace a).length ≤ 64 := by
  have debit (c : Address) (enough : Bool) :
      (debitTrace (buffers a) c enough).length ≤ 12 := by
    cases enough <;> simp [debitTrace,diffTrace,clampTrace,saveTrace]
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

theorem startLimit (a : Invocation) : (startLog a).count ≤ 128 := by
  have pre := leadLimit a
  have helper : (pnTrace a).length ≤ 7 := by
    simp [pnTrace,Space.Registered.trace]
  have count (c : Address) (test : Bool) :
      (countTrace (buffers a) c test).length ≤ 12 := by
    cases test <;> simp [countTrace,countRead]
  have bounded := count (countPtr a) (decide (pending a ≠ 0))
  unfold startLog
  dsimp only
  split <;> simp only [PrefixLog.count,List.length_append,initTrace,
    spaceSetup,List.length_nil,List.length_cons] <;> omega

theorem exitLimit (p : Buffers) : (exitTrace p).length ≤ 32 := by
  simp [exitTrace,testTrace,returnTrace]

end Quic.RecordGone.RISCV64