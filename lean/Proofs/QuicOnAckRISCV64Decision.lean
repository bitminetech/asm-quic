import Proofs.QuicOnAckRISCV64Evidence
import Proofs.QuicOnAckDecision

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

def decisionLog (b : Buffers) (k : SpaceID) : Decision → List Event
  | .keep => sentinelLog b ++ (olderLog b)
  | .increase => sentinelLog b ++ (olderLog b ++ (advanceLog b k))
  | .first => sentinelLog b ++ (peerSpaceLog b ++ (advanceLog b k))
  | .server => sentinelLog b ++ (peerSpaceLog b ++ (peerRoleLog b ++ (advanceLog b k)))
  | .confirmed => sentinelLog b ++ (peerSpaceLog b ++ (peerRoleLog b ++ (confirmedLog b ++ (advanceLog b k))))
  | .validated => sentinelLog b ++ (peerSpaceLog b ++ (peerRoleLog b ++ (confirmedLog b ++ (evidenceLog b ++ (advanceLog b k)))))

theorem decisionScope (e : Loaded l a) (k : SpaceID) (d : Decision) :
    Scoped .linuxRV a.b (decisionLog a.b k d) := by
  cases d
  · exact (sentinelScope e).append ((olderScope e))
  · exact (sentinelScope e).append ((olderScope e).append ((advanceScope e k)))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((advanceScope e k)))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((peerRoleScope e).append ((advanceScope e k))))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((peerRoleScope e).append ((confirmedScope e).append ((advanceScope e k)))))
  · exact (sentinelScope e).append ((peerSpaceScope e).append ((peerRoleScope e).append ((confirmedScope e).append ((evidenceScope e).append ((advanceScope e k))))))

theorem decisionBound (b : Buffers) (k : SpaceID) (d : Decision) :
    (decisionLog b k d).length ≤ 12 := by
  cases d <;> simp [decisionLog,sentinelLog,olderLog,peerSpaceLog,peerRoleLog,
    confirmedLog,evidenceLog,advanceLog]

theorem decideLargest (e : Loaded l a) (h : Comparing l a q k m s 94) :
    let d := decision a.b q k m
    ∃ t, Path engine .linuxRV a.b (decisionLog a.b k d) s t ∧
      Staged l a q k m (d.update a.b m k) d.flags t 140 := by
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

end Quic.OnAck.RISCV64
