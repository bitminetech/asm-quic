import Proofs.QuicCertExtsPolicyWrite
import Proofs.QuicCertExtsARM64IssuePolicy

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

theorem Kept.policy {bs : List UInt8} (r : PolicyResumed a s t bs) :
    Kept s t := by
  have h := r.kept
  constructor
  · exact h.1 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 20 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 21 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 23 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 24 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 22 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 25 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 26 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 27 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 28 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact h.1 18 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have eq := congrArg State.vregs h.2
    exact eq
  · have eq := congrArg State.tpidrEl0 h.2
    exact eq
  · have eq := congrArg State.fpsr h.2
    exact eq

def consultLog (b : Buffers) (os : OS) (bs : List UInt8) :=
  ((preparePolicyLog b os ++ issuePolicyLog b os).map Observation.step) ++ [policyLog b bs os]

theorem consultBound (b : Buffers) (os : OS) (bs : List UInt8) :
    cost (consultLog b os bs) ≤ 48 := by
  rw [consultLog,cost_append,cost_steps,cost_one]
  exact Nat.add_le_add (show (preparePolicyLog b os ++ issuePolicyLog b os).length ≤ 8 from Nat.le_refl 8)
    (policyLength (policyKey os.profile b bs))

theorem consult (e : Loaded load a) (c : Triple a s d i x y z)
    {r : Result} (acc : Accumulator os.profile a.b (bytes s.mem) r) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (consultLog a.b os [x,y,z]) s t ∧
      BelowTable os.profile a.b (bytes s.mem) (bytes t.mem) ∧ Accumulator os.profile a.b (bytes t.mem) r ∧
      ForPolicy a t 692 d i ∧ reg t 0 = 0 ∧
      wordAt (bytes t.mem) (a.b.slot os.profile 80) = (ExtUnderstood.reference [x,y,z]).2 := by
  obtain ⟨u,path,m,p⟩ := preparePolicy e c
  obtain ⟨delta,data⟩ := policyBuffer_ok e.geometry (bytes s.mem) x y z
  rw [←m] at delta data
  obtain ⟨v,call,f,bank,k,stage,cell⟩ := issuePolicy e p data
  obtain ⟨t,child,h⟩ := runPolicy e rfl f bank stage
  have kept := k.chain (Kept.policy h)
  have resume : a.b.policyResume os.profile = a.b.entry + BitVec.ofNat 64 692 := by
    cases os <;> rfl
  have live := kept.live (pc := 692) p.ready.active
    ⟨h.pc.trans resume,h.live,h.frame⟩ h.stack h.bank
  obtain ⟨change,ac,ans⟩ := policyWrite e.geometry acc delta cell h.memory
  exact ⟨t,.append (.block (path.append call) ((preparePolicyScope e).append (issuePolicyScope e))) child,
    change,ac,⟨kept.ready p.ready live,kept.limit.trans p.limit⟩,h.status,ans⟩

end Quic.CertExts.ARM64
