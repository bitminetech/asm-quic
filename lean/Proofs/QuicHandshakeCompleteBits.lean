import Proofs.QuicHandshakeCompletePhase

namespace Quic.HandshakeComplete.Registered

open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.DiscardSpace.Registered (word_bytes)

def completed (m : Bytes) (c : Nat) : Address :=
  if server m c then (flagsWord m c ||| 18) ||| 72 else flagsWord m c ||| 18

def flagged (m : Bytes) (c : Nat) := StreamLost.writeWord (staged m c) (c+72) (completed m c)

theorem commit_flags (m : Bytes) (c : Nat) :
    StreamLost.writeWord (flagged m c) (c+8) 2 = activate m c := by
  unfold flagged completed
  rw [word_bytes,word_bytes]
  by_cases h : server m c
  · rw [if_pos h,BitVec.toNat_or,done_flags]
    simp only [activate,if_pos h]; rfl
  · rw [if_neg h,done_flags]
    simp only [activate,if_neg h]; rfl

theorem announce_flags (m : Bytes) (c : Nat) :
    StreamLost.writeWord (staged m c) (c+72) (flagsWord m c ||| 18) = announced m c := by
  rw [word_bytes,done_flags]; rfl

theorem announce_state (m : Bytes) (c : Nat) :
    StreamLost.writeWord (announced m c) (c+8) 2 = pending m c := by
  rw [word_bytes];rfl

end Quic.HandshakeComplete.Registered
