import Proofs.QuicCertExtsSeries
import Proofs.QuicCertExtsRISCV64Fold

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def componentLog (b : Buffers) (cursor : Nat) (prev : UInt8) :=
  (fetchLog b cursor ++ continuationLog b) ++
    (if prev.toNat < 128 then paddingLog b else [])

theorem componentBound (b : Buffers) (cursor : Nat) (prev : UInt8) :
    (componentLog b cursor prev).length ≤ 6 := by
  unfold componentLog
  split <;> simp [fetchLog,continuationLog,paddingLog]

theorem component (e : Loaded load a) (c : Folding a s 204 pos width stop n cursor prev acc)
    (sample : Sample a.b (original a) cursor v) :
    ∃ t, Runs a (componentLog a.b cursor prev) s t ∧
      Scoped .linuxRV a.b (componentLog a.b cursor prev) ∧
      bytes a t = bytes a s ∧
      Fetched a t (if prev.toNat < 128 ∧ v = 128 then 562 else 224) pos width stop n cursor prev acc v := by
  obtain ⟨u,read,mem1,got⟩ := fetchByte e c sample
  obtain ⟨w,test,mem2,after⟩ := continuation e got
  have run := read.append test
  have scope := (fetchScope e sample.fits).append (continuationScope e)
  unfold componentLog
  by_cases low : prev.toNat < 128
  · rw [if_neg (fun bad => bad low)] at after
    obtain ⟨t,last,mem3,res⟩ := padding e after
    simp only [low,if_true,true_and]
    exact ⟨t,run.append last,scope.append (paddingScope e),mem3.trans (mem2.trans mem1),res⟩
  · rw [if_pos low] at after
    simp only [low,if_false,false_and,List.append_nil]
    exact ⟨w,run,scope,mem2.trans mem1,after⟩

def seriesLog (b : Buffers) (cursor : Nat) (prev : UInt8) : Key → List Event
  | [] => unfinishedLog b
  | v :: xs =>
    let head := componentLog b cursor prev
    if prev.toNat < 128 ∧ v = 128 then head
    else (head ++ foldLog b) ++ seriesLog b (cursor+1) v xs

theorem seriesBound (b : Buffers) (cursor : Nat) (prev : UInt8) (xs : Key) :
    (seriesLog b cursor prev xs).length ≤ 12*xs.length + 2 := by
  induction xs generalizing prev cursor with
  | nil => exact (show 1 ≤ 12*0+2 by decide)
  | cons v xs ih =>
    have recBound := ih (cursor+1) v
    have bound := componentBound b cursor prev
    have size : (foldLog b).length ≤ 6 := by change 5 ≤ 6;decide
    rw [seriesLog,List.length_cons]
    split
    · omega
    · rw [List.length_append,List.length_append];omega

end Quic.CertExts.RISCV64
