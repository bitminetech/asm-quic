import Proofs.QuicDerTimeARM64Ordinary
import Proofs.QuicDerTimeARM64Leap

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat}

def limitLog (b : Buffers) (x : Input) (n : Nat) :=
  isFebLog b ++ (if value x n 1 = 2#64 then
    centuriesLog b ++ (selectLog b ++ leapLog b) else ordinaryLog b)

theorem limitScope (e : Loaded load a) (n : Nat) :
    Scoped os.profile a.b (limitLog a.b a.input n) := by
  refine (isFebScope e).append ?_
  split
  · exact (centuriesScope e).append ((selectScope e).append (leapScope e))
  · exact ordinaryScope e

theorem limitBound (b : Buffers) (x : Input) (n : Nat) :
    (limitLog b x n).length ≤ 12 := by
  unfold limitLog
  split
  · simp [isFebLog,centuriesLog,selectLog,leapLog]
  · simp [isFebLog,ordinaryLog]

theorem monthLength (e : Loaded load a) (c : DateReg a s n 256)
    (ok : ¬ 11 < (value a.input n 1 - 1#64).toNat) :
    ∃ t, Runs a (limitLog a.b a.input n) s t ∧ Limited a t n 312 := by
  obtain ⟨u,r,h⟩ := isFeb e c
  unfold limitLog
  by_cases feb : value a.input n 1 = 2#64
  · rw [if_pos feb] at h ⊢
    obtain ⟨v,q,d⟩ := centuries e h
    obtain ⟨w,k,m⟩ := selectBase e d
    obtain ⟨t,l,z⟩ := leapDays e m feb
    exact ⟨t,r.append (q.append (k.append l)),z⟩
  · rw [if_neg feb] at h ⊢
    obtain ⟨t,q,z⟩ := ordinaryDays e h ok feb
    exact ⟨t,r.append q,z⟩

end Quic.DerTime.ARM64
