import Proofs.QuicCertExtsRISCV64Component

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

def seriesPC (xs : Key) := if xs = [] then 240 else 204

def Scanned (a : Invocation) (s : RAMMachine) (pos width stop n : Nat) (acc : Address) : Prop :=
  ∃ last, Folding a s 244 pos width stop n (pos+width) last acc

theorem scanSeries (e : Loaded load a) {xs : Key}
    (data : Series a.b (original a) cursor xs)
    (rest : cursor + xs.length = pos+width)
    (c : Folding a s (seriesPC xs) pos width stop n cursor prev acc) :
    ∃ t, Runs a (seriesLog a.b cursor prev xs) s t ∧
      Scoped .linuxRV a.b (seriesLog a.b cursor prev xs) ∧ bytes a t = bytes a s ∧
      (if oidTail prev xs then Scanned a t pos width stop n (xs.foldl pushByte acc)
        else Live a t 562) := by
  induction xs generalizing cursor prev acc s with
  | nil =>
    simp only [seriesPC,if_true] at c
    obtain ⟨t,run,same,done⟩ := unfinished e c
    refine ⟨t,run,unfinishedScope e,same,?_⟩
    simp only [oidTail,decide_eq_true_eq]
    by_cases ok : prev.toNat < 128
    · rw [if_pos ok]
      rw [if_neg (fun bad => bad ok)] at done
      simp only [List.length_nil,Nat.add_zero] at rest
      rw [rest] at done
      exact ⟨prev,done⟩
    · rw [if_neg ok]
      rw [if_pos ok] at done
      exact done.measured.ready.active
  | cons v xs ih =>
    simp only [seriesPC,List.cons_ne_nil,if_false] at c
    obtain ⟨u,run,scope,same,got⟩ := component e c data.head
    rw [seriesLog,oidTail]
    by_cases bad : prev.toNat < 128 ∧ v = 128
    · rw [if_pos bad,if_pos bad]
      rw [if_pos bad] at got
      exact ⟨u,run,scope,same,got.folding.measured.ready.active⟩
    · rw [if_neg bad,if_neg bad]
      rw [if_neg bad] at got
      have bound := data.within.stop
      rw [List.length_cons] at rest bound
      obtain ⟨w,path,mem,step⟩ := foldByte e got (by omega) (by omega)
      have pc : (if cursor+1 < pos+width then 204 else 240) = seriesPC xs := by
        unfold seriesPC
        simp only [← List.length_eq_zero_iff]
        split <;> split <;> omega
      rw [pc] at step
      obtain ⟨t,suffix,permittedTail,unchanged,outcome⟩ := ih data.tail (by omega) step
      exact ⟨t,(run.append path).append suffix,(scope.append (foldScope e)).append permittedTail,
        unchanged.trans (mem.trans same),outcome⟩

end Quic.CertExts.RISCV64
