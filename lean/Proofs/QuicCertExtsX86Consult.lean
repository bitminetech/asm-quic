import Proofs.QuicCertExtsPolicyWrite
import Proofs.QuicCertExtsX86IssuePolicy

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



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

theorem Kept.policy {bs : List UInt8} (r : PolicyResumed a s t bs) :
    Kept s t := by
  have h := r.kept
  constructor
  · exact h.1 .rbx (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .rbp (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r12 (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r14 (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r15 (by decide) (by decide) (by decide) (by decide)
  · exact h.1 .r13 (by decide) (by decide) (by decide) (by decide)
  · have ext := h.2.2.2
    unfold Quic.HeapFree.X86_64.ambient
    rw [h.2.1]
    have eq := congrArg (fun u : Cpu => (s.flags.df,u.fsBase,u.gsBase,u.xmm,u.mxcsr,u.mmx)) ext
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
      ForPolicy a t 821 d i ∧ t.regs.rax = 0 ∧
      wordAt (bytes t.mem) (a.b.slot os.profile 80) = (ExtUnderstood.reference [x,y,z]).2 := by
  obtain ⟨u,path,m,p⟩ := preparePolicy e c
  obtain ⟨delta,data⟩ := policyBuffer_ok e.geometry (bytes s.mem) x y z
  rw [←m] at delta data
  obtain ⟨v,call,f,bank,k,stage,cell⟩ := issuePolicy e p data
  obtain ⟨t,child,h⟩ := runPolicy e rfl f bank stage
  have kept := k.chain (Kept.policy h)
  have resume : a.b.policyResume os.profile = a.b.entry + BitVec.ofNat 64 821 := by
    cases os <;> rfl
  have live := kept.live (pc := 821) p.ready.active
    ⟨h.pc.trans resume,h.live,h.frame⟩ h.stack h.bank
  obtain ⟨change,ac,ans⟩ := policyWrite e.geometry acc delta cell h.memory
  exact ⟨t,.append (.block (path.append call) ((preparePolicyScope e).append (issuePolicyScope e))) child,
    change,ac,⟨kept.ready p.ready live,kept.limit.trans p.limit⟩,h.status,ans⟩

end Quic.CertExts.X86_64
