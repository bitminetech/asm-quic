import Proofs.QuicCertExtsDelta
import Proofs.QuicCertExtsRISCV64Issue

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


def returnOffset : Site → Nat
  | .wrapper => 72
  | .item => 122
  | .oid => 166
  | .field => 322
  | .octets => 386

def roundLog (b : Buffers) (j : Site) (i : Nat) (x : Input) :=
  ((prepLog b j ++ issueLog b j).map Observation.step) ++ [derLog b j i x.data.toList]

theorem roundBound (b : Buffers) (j : Site) (i : Nat) (x : Input) :
    cost (roundLog b j i x) ≤ 54 := by
  have len : (prepLog b j ++ issueLog b j).length ≤ 8 := by cases j <;> exact Nat.le_of_lt (by change 7 < 8;decide)
  rw [roundLog,cost_append,cost_steps,cost_one]
  exact Nat.add_le_add len (derLength _)

structure Returned (a : Invocation) (s t : RAMMachine) (j : Site) (i n : Nat) (x : Input) : Prop where
  ready : Ready a t (returnOffset j) i n
  kept : Kept s t
  delta : DerChange .linuxRV a.b (bytes a s) (bytes a t)
  status : HasWord t 10 (DerNext.outcome x).1
  fields : ∀ v, DerNext.reference x = some v → Parsed .linuxRV a.b (bytes a t) v

theorem runHeader (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (w : Window a.b (original a) i x)
    (c : Ready a s (prepOffset j 0) i n) (limit : HasWord s (limitReg j) (BitVec.ofNat 64 (i+x.size))) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (roundLog a.b j i x) s t ∧
      Returned a s t j i n x := by
  obtain ⟨u,path,p⟩ := prepare e j (x := x) c limit
  have ready := p.kept.ready c p.live
  rw [toIssue] at ready
  obtain ⟨v,call,issued⟩ := issue e j ready p.args w
  obtain ⟨t,child,r⟩ := runDer e w.listWithin issued.frame issued.bank issued.staged
  have kept := (p.kept.chain issued.kept).chain (Kept.der r)
  have resume : a.b.resume .linuxRV j = a.b.entry + BitVec.ofNat 64 (returnOffset j) := by
    cases j <;> rfl
  have status := r.status
  have mem := r.memory
  rw [childOutcome] at status mem
  refine ⟨t,.append (.block (path.append call) ((prepScope e j).append (issueScope e j))) child,
    kept.ready c ?_,kept,?_,status,?_⟩
  · exact kept.live c.active (r.pc.trans (congrArg some resume)) r.frame r.bank
  · have d : DerChange .linuxRV a.b (bytes a s) (bytes a u) := by
      rw [p.memory];exact descriptorDelta e.geometry _ _ _
    rw [mem]
    exact (d.chain (DerChange.stack issued.delta (by decide))).chain (effectDelta e.geometry _ _)
  · intro val valid
    rw [mem,DerNext.outcome,valid]
    exact parsed e.geometry _ val

end Quic.CertExts.RISCV64
