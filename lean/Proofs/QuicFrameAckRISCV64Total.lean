import Proofs.QuicFrameAckMissing
import Proofs.QuicFrameAckRISCV64FinishRanges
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

def rangeLog (z : Recovery a) (x : Packet) (delay count largest first : Nat) (suffix tail : Wire) :
    List (Observation (children z).Log) :=
  let lo := largest-first
  let rs := [Range.mk lo largest]
  loopStartLog a x delay suffix (pairChildren a (recoveryChildren z)) ++
    ((rangePlan a x (recoveryChildren z)).log count lo 1 tail ++
      exitLog z x (rangesEnd count lo rs tail))

def parserLog (z : Recovery a) (x : Packet) : List (Observation (children z).Log) :=
  match triple x.wire with
  | none => shortLog a x (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z))))
  | some (largest,delay,count,suffix) =>
    if x.nextPN.toNat ≤ largest then unsentLog a x (singleChildren a (pairChildren a (recoveryChildren z)))
    else
      match Quic.FrameAck.decode suffix with
      | none => throughFirstLog a x delay suffix (pairChildren a (recoveryChildren z)) ++
          (failedShort a.b).map Observation.step
      | some (first,tail) =>
        if first ≤ largest then rangeLog z x delay count largest first suffix tail
        else limitedLog a x delay suffix (pairChildren a (recoveryChildren z)) ++
          (failedRange a.b).map Observation.step

def plan (z : Recovery a) (x : Packet) (es : RecoveryTrace) :=
  parserLog z x ++ completionLog z x.result es

variable {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input}
    {delay prior count : Nat} {rs : List Range} {wire : Wire} {s : RAMMachine}

theorem throughRanges (e : Loaded l a) (z : Recovery a) (dec : DecoderLease a)
    (valid : x.Valid a.b (bytes a a.initial))
    (owner : Owner .linuxRV a.b z.b x (bytes a a.initial) d loss)
    (spaceCode : SpaceImage a) (v : SingleGrant a) (pr : PairGrant l a) (endOK : EndValid a.b)
    {largest first : Nat} {suffix tail : Wire}
    (full : triple x.wire = some (largest,delay,count,suffix))
    (sent : largest < x.nextPN.toNat)
    (one : Quic.FrameAck.decode suffix = some (first,tail)) (fit : first ≤ largest) :
    ∃ es t, Route engine .linuxRV a.b (children z)
      (rangeLog z x delay count largest first suffix tail ++ completionLog z x.result es) a.initial t ∧
      Concluded z x d loss es t := by
  obtain ⟨ref,u,path,_,_,loop⟩ := loopStart e dec spaceCode v valid endOK (pairChildren a (recoveryChildren z)) full sent one fit
  obtain ⟨w,run,_,final⟩ := walk e pr (recoveryChildren z) loop
  rw [rangesResult] at ref
  obtain ⟨es,t,last,done⟩ := finishRanges e z dec valid owner ref final
  simp only [rangeLog,List.append_assoc]
  exact ⟨es,t,path.append (run.append last),done⟩

theorem total (e : Loaded l a) (z : Recovery a) (dec : DecoderLease a)
    (valid : x.Valid a.b (bytes a a.initial))
    (owner : Owner .linuxRV a.b z.b x (bytes a a.initial) d loss)
    (spaceCode : SpaceImage a) (v : SingleGrant a) (pr : PairGrant l a) (endOK : EndValid a.b) :
    ∃ es t, Route engine .linuxRV a.b (children z) (plan z x es) a.initial t ∧
      Concluded z x d loss es t := by
  unfold plan parserLog
  cases full : triple x.wire with
  | none =>
    obtain ⟨t,run,abi,status,next,err,arena,fixed,_⟩ := shortHeader e dec valid (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))) full
    simp only [Concluded,missingTriple full,completionLog,List.append_nil]
    exact ⟨[],t,run,rfl,abi,status,next,err,arena,fixed⟩
  | some vals =>
    obtain ⟨largest,delay,count,suffix⟩ := vals
    by_cases high : x.nextPN.toNat ≤ largest
    · obtain ⟨ref,t,run,abi,status,next,err,arena,fixed,_⟩ :=
        unsent e dec spaceCode valid (singleChildren a (pairChildren a (recoveryChildren z))) full high
      rw [ref] at next err
      simp only [if_pos high,Concluded,ref,completionLog,List.append_nil]
      exact ⟨[],t,run,rfl,abi,status,next,err,arena,fixed⟩
    simp only [if_neg high]
    have sent := Nat.lt_of_not_ge high
    cases one : Quic.FrameAck.decode suffix with
    | none =>
      obtain ⟨t,run,abi,status,next,err,arena,fixed,_,_⟩ :=
        shortFirst e dec spaceCode v valid endOK (pairChildren a (recoveryChildren z)) full sent one
      simp only [Concluded,missingFirst full sent one,completionLog,List.append_nil]
      exact ⟨[],t,run,rfl,abi,status,next,err,arena,fixed⟩
    | some field =>
      obtain ⟨first,tail⟩ := field
      by_cases fit : first ≤ largest
      · simp only [if_pos fit]
        exact throughRanges e z dec valid owner spaceCode v pr endOK full sent one fit
      · obtain ⟨ref,t,run,abi,status,next,err,arena,fixed,_,_⟩ :=
          malformedFirst e dec spaceCode v valid endOK (pairChildren a (recoveryChildren z)) full sent one (Nat.lt_of_not_ge fit)
        rw [ref] at next err
        simp only [if_neg fit,Concluded,ref,completionLog,List.append_nil]
        exact ⟨[],t,run,rfl,abi,status,next,err,arena,fixed⟩

end Quic.FrameAck.RISCV64
