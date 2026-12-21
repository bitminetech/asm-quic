import Proofs.QuicFrameAckRISCV64RecoveryFinish
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.OnAck.Registered (Batch)

def completionLog (z : Recovery a) (out : Outcome) (es : RecoveryTrace) :
    List (Observation (children z).Log) :=
  match out with
  | .ack _ _ => recoveryLog z es
  | _ => []

def Concluded (z : Recovery a) (x : Packet) (d : Batch) (loss : DetectLoss.Expected.Input)
    (es : RecoveryTrace) (t : RAMMachine) : Prop :=
  match x.result with
  | .ack _ q => RecoveryProof z d loss q es ∧ Recovered z x d loss q t
  | out => es = [] ∧ Failed a x out t

def exitLog (z : Recovery a) (x : Packet) : RangeExit → List (Observation (children z).Log)
  | .short => (failedShort a.b).map Observation.step
  | .invalid _ => (failedRange a.b).map Observation.step
  | .complete _ _ wire =>
    ecnLog a x wire (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))) ++
      match (if x.ecn then decodeECN wire else some wire) with
      | none => (failedShort a.b).map Observation.step
      | some _ => []

variable {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input}
    {delay prior count : Nat} {rs : List Range} {wire : Wire} {s : RAMMachine}

theorem finishRanges (e : Loaded l a) (z : Recovery a) (dec : DecoderLease a)
    (valid : x.Valid a.b (bytes a a.initial))
    (owner : Owner .linuxRV a.b z.b x (bytes a a.initial) d loss)
    {phase : RangeExit} (ref : x.result = phase.result x delay)
    (h : atExit l a x delay s phase) :
    ∃ es t, Route engine .linuxRV a.b (children z)
      (exitLog z x phase ++ completionLog z x.result es) s t ∧
      Concluded z x d loss es t := by
  cases phase with
  | short =>
    have err : x.result = .truncated := ref
    obtain ⟨t,run,final⟩ := Short.finish h e (children z)
    simp only [Concluded,err,completionLog,List.append_nil]
    exact ⟨[],t,run,rfl,final⟩
  | invalid tail =>
    have err : x.result = .frameEncoding (x.wire.length-tail.length) := ref
    obtain ⟨t,run,final⟩ := Rejected.finish (tail := tail) h e (children z)
    simp only [Concluded,err,completionLog,List.append_nil]
    exact ⟨[],t,run,rfl,final⟩
  | complete prior rs wire =>
    obtain ⟨u,run,_,after⟩ := throughEcn e dec valid (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z))))
      (show Gate l a x delay 0 prior rs wire s from h)
    rw [RangeExit.result,remaining,additional] at ref
    rw [exitLog]
    cases stage : (if x.ecn then decodeECN wire else some wire) with
    | none =>
      rw [stage] at after ref
      have err : x.result = .truncated := ref
      obtain ⟨t,ret,final⟩ := Short.finish after e (children z)
      simp only [Concluded,err,completionLog,List.append_nil]
      exact ⟨[],t,run.append ret,rfl,final⟩
    | some tail =>
      rw [stage] at after ref
      have ack : x.result = .ack (x.wire.length-tail.length) (parsed x delay rs) := ref
      obtain ⟨es,t,ret,proof,final⟩ := recover e z valid owner ack
        (show Publish l a x delay prior rs tail u from after)
      simp only [Concluded,ack,completionLog,List.append_nil]
      exact ⟨es,t,run.append ret,proof,final⟩

end Quic.FrameAck.RISCV64
