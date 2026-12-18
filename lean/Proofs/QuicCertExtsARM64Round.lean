import Proofs.QuicCertExtsDelta
import Proofs.QuicCertExtsARM64Issue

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


def returnOffset : Site → Nat
  | .wrapper => 84
  | .item => 156
  | .oid => 216
  | .field => 420
  | .octets => 504

def roundLog (b : Buffers) (os : OS) (j : Site) (i : Nat) (x : Input) :=
  ((prepLog b os j ++ issueLog b os j).map Observation.step) ++ [derLog b j i x.data.toList os]

theorem roundBound (b : Buffers) (os : OS) (j : Site) (i : Nat) (x : Input) :
    cost (roundLog b os j i x) ≤ 54 := by
  have len : (prepLog b os j ++ issueLog b os j).length ≤ 8 := by cases j <;> exact Nat.le_of_lt (by change 6 < 8;decide)
  rw [roundLog,cost_append,cost_steps,cost_one]
  exact Nat.add_le_add len (derLength os _)

structure Returned (a : Invocation os) (s t : State) (j : Site) (i n : Nat) (x : Input) : Prop where
  ready : Ready a t (returnOffset j) i n
  kept : Kept s t
  delta : DerChange os.profile a.b (bytes s.mem) (bytes t.mem)
  status : reg t 0 = (DerNext.outcome x).1
  fields : ∀ v, DerNext.reference x = some v → Parsed os.profile a.b (bytes t.mem) v

theorem runHeader (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (w : Window a.b (original a) i x)
    (c : Ready a s (prepOffset j 0) i n) (limit : reg s (limitReg j) = BitVec.ofNat 64 (i+x.size)) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (roundLog a.b os j i x) s t ∧
      Returned a s t j i n x := by
  obtain ⟨u,path,p⟩ := prepare e j (x := x) c limit
  have ready := p.kept.ready c p.live
  rw [toIssue] at ready
  obtain ⟨v,call,issued⟩ := issue e j ready p.args w
  obtain ⟨t,child,r⟩ := runDer e w.listWithin issued.frame issued.bank issued.staged
  have kept := (p.kept.chain issued.kept).chain (Kept.der r)
  have resume : a.b.resume os.profile j = a.b.entry + BitVec.ofNat 64 (returnOffset j) := by
    cases os <;> cases j <;> rfl
  have status := r.status
  have mem := r.memory
  rw [childOutcome] at status mem
  refine ⟨t,.append (.block (path.append call) ((prepScope e j).append (issueScope e j))) child,
    kept.ready c ?_,kept,?_,status,?_⟩
  · exact kept.live c.active ⟨r.pc.trans resume,r.live,r.frame⟩ r.stack r.bank
  · have d : DerChange os.profile a.b (bytes s.mem) (bytes u.mem) := by
      rw [p.memory];exact descriptorDelta e.geometry _ _ _
    rw [mem]
    exact (d.chain (DerChange.stack issued.delta (by decide))).chain (effectDelta e.geometry _ _)
  · intro val valid
    rw [mem,DerNext.outcome,valid]
    exact parsed e.geometry _ val

end Quic.CertExts.ARM64
