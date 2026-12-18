import Proofs.QuicCertExtsX86Component

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def seriesPC (xs : Key) := if xs = [] then 385 else 341

def Scanned (a : Invocation os) (s : Cpu) (pos width stop n : Nat) (acc : Address) : Prop :=
  ∃ last, Folding a s 397 pos width stop n (pos+width) last acc

theorem scanSeries (e : Loaded load a) {xs : Key}
    (data : Series a.b (original a) cursor xs)
    (rest : cursor + xs.length = pos+width)
    (c : Folding a s (seriesPC xs) pos width stop n cursor prev acc) :
    ∃ t, Runs a (seriesLog a.b cursor prev xs) s t ∧
      Scoped os.profile a.b (seriesLog a.b cursor prev xs) ∧ bytes t.mem = bytes s.mem ∧
      (if oidTail prev xs then Scanned a t pos width stop n (xs.foldl pushByte acc)
        else Live a t 864) := by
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
      have pc : (if cursor+1 < pos+width then 341 else 385) = seriesPC xs := by
        unfold seriesPC
        simp only [← List.length_eq_zero_iff]
        split <;> split <;> omega
      rw [pc] at step
      obtain ⟨t,suffix,permittedTail,unchanged,outcome⟩ := ih data.tail (by omega) step
      exact ⟨t,(run.append path).append suffix,(scope.append (foldScope e)).append permittedTail,
        unchanged.trans (mem.trans same),outcome⟩

end Quic.CertExts.X86_64
