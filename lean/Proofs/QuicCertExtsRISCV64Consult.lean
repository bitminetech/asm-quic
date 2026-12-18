import Proofs.QuicCertExtsPolicyWrite
import Proofs.QuicCertExtsRISCV64IssuePolicy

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



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

theorem Kept.policy {bs : List UInt8} (r : PolicyResumed a s t bs) :
    Kept s t := by
  constructor
  · intro v h
    change t.regs.get? .x9 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x18 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x19 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x21 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x22 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x20 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x23 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x24 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x25 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x26 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x2 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h

def consultLog (b : Buffers)  (bs : List UInt8) :=
  ((preparePolicyLog b ++ issuePolicyLog b).map Observation.step) ++ [policyLog b bs]

theorem consultBound (b : Buffers)  (bs : List UInt8) :
    cost (consultLog b bs) ≤ 48 := by
  rw [consultLog,cost_append,cost_steps,cost_one]
  exact Nat.add_le_add (show (preparePolicyLog b ++ issuePolicyLog b).length ≤ 8 from Nat.le_refl 8)
    (policyLength (policyKey .linuxRV b bs))

theorem consult (e : Loaded load a) (c : Triple a s d i x y z)
    {r : Result} (acc : Accumulator .linuxRV a.b (bytes a s) r) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (consultLog a.b [x,y,z]) s t ∧
      BelowTable .linuxRV a.b (bytes a s) (bytes a t) ∧ Accumulator .linuxRV a.b (bytes a t) r ∧
      ForPolicy a t 540 d i ∧ HasWord t 10 (0) ∧
      wordAt (bytes a t) (a.b.slot .linuxRV 80) = (ExtUnderstood.reference [x,y,z]).2 := by
  obtain ⟨u,path,m,p⟩ := preparePolicy e c
  obtain ⟨delta,data⟩ := policyBuffer_ok e.geometry (bytes a s) x y z
  rw [←m] at delta data
  obtain ⟨v,call,f,bank,k,stage,cell⟩ := issuePolicy e p data
  obtain ⟨t,child,h⟩ := runPolicy e rfl f bank stage
  have kept := k.chain (Kept.policy h)
  have resume : a.b.policyResume .linuxRV = a.b.entry + BitVec.ofNat 64 540 := by
    rfl
  have live := kept.live (pc := 540) p.ready.active
    (h.pc.trans (congrArg some resume)) h.frame h.bank
  obtain ⟨change,ac,ans⟩ := policyWrite e.geometry acc delta cell h.memory
  exact ⟨t,.append (.block (path.append call) ((preparePolicyScope e).append (issuePolicyScope e))) child,
    change,ac,⟨kept.ready p.ready live,kept.limit _ p.limit⟩,h.status,ans⟩

end Quic.CertExts.RISCV64
