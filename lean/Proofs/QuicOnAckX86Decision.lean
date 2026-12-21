import Proofs.QuicOnAckX86Evidence
import Proofs.QuicOnAckDecision

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

def decisionLog (p : Profile) (b : Buffers) (k : SpaceID) : Decision → List Event
  | .keep => sentinelLog b ++ (olderLog b)
  | .increase => sentinelLog b ++ (olderLog b ++ (advanceLog b k))
  | .first => sentinelLog b ++ (peerSpaceLog b ++ (advanceLog b k))
  | .server => sentinelLog b ++ (peerSpaceLog b ++ (peerRoleLog b ++ (advanceLog b k)))
  | .confirmed => sentinelLog b ++ (peerSpaceLog b ++ (peerRoleLog b ++ (confirmedLog b ++ (advanceLog b k))))
  | .validated => sentinelLog b ++ (peerSpaceLog b ++ (peerRoleLog b ++ (confirmedLog b ++ (evidenceLog p b ++ (advanceLog b k)))))

theorem decisionScope (e : Loaded l a) (k : SpaceID) (d : Decision) :
    Scoped os.profile a.b (decisionLog os.profile a.b k d) := by
  cases d
  · exact (sentinelScope e).append ((olderScope e))
  · exact (sentinelScope e).append ((olderScope e).append ((advanceScope e k)))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((advanceScope e k)))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((peerRoleScope e).append ((advanceScope e k))))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((peerRoleScope e).append ((confirmedScope e).append ((advanceScope e k)))))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((peerRoleScope e).append ((confirmedScope e).append ((evidenceScope e).append ((advanceScope e k))))))

theorem decisionBound (p : Profile) (b : Buffers) (k : SpaceID) (d : Decision) :
    (decisionLog p b k d).length ≤ 11 := by
  cases d <;> simp [decisionLog,sentinelLog,olderLog,peerSpaceLog,peerRoleLog,
    confirmedLog,evidenceLog,advanceLog]

theorem decideLargest (e : Loaded l a) (h : Comparing a q k m s 120) :
    let d := decision a.b q k m
    ∃ t, Path engine os.profile a.b (decisionLog os.profile a.b k d) s t ∧
      Staged a q k m (d.update a.b m k) d.flags t 166 := by
  dsimp only [decision]
  obtain ⟨u1,r0,h1⟩ := sentinel e h
  by_cases c0 : prior a.b m k ≠ -1
  · rw [if_pos c0] at h1 ⊢
    obtain ⟨u2,r1,h2⟩ := older e h1
    by_cases c1 : (largest a.b m).toNat ≤ (prior a.b m k).toNat
    · rw [if_pos c1] at h2 ⊢
      exact ⟨u2,r0.append r1,h2.stage⟩
    rw [if_neg c1] at h2 ⊢
    obtain ⟨t,r2,done⟩ := advance e h2.stage
    exact ⟨t,r0.append (r1.append r2),done⟩
  rw [if_neg c0] at h1 ⊢
  obtain ⟨u2,r1,h2⟩ := peerSpace e h1
  by_cases c1 : q.space ≠ 1
  · rw [if_pos c1] at h2 ⊢
    obtain ⟨t,r2,done⟩ := advance e h2.stage
    exact ⟨t,r0.append (r1.append (r2)),done⟩
  rw [if_neg c1] at h2 ⊢
  obtain ⟨u3,r2,h3⟩ := peerRole e h2
  by_cases c2 : wordAt m (a.b.connection+16) ≠ 0
  · rw [if_pos c2] at h3 ⊢
    obtain ⟨t,r3,done⟩ := advance e h3.stage
    exact ⟨t,r0.append (r1.append (r2.append (r3))),done⟩
  rw [if_neg c2] at h3 ⊢
  obtain ⟨u4,r3,h4⟩ := confirmed e h3
  by_cases c3 : wordAt m (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos c3] at h4 ⊢
    obtain ⟨t,r4,done⟩ := advance e h4.stage
    exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),done⟩
  rw [if_neg c3] at h4 ⊢
  obtain ⟨u5,r4,h5⟩ := markEvidence e h4
  obtain ⟨t,r5,done⟩ := advance e h5
  exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),done⟩

end Quic.OnAck.X86_64
