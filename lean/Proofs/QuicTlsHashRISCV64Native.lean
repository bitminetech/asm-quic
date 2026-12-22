import Proofs.QuicTlsHashRISCV64Return

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}


variable {base : Addr} {perm : Rights}
attribute [local irreducible] Crypto.RISCV64.image callCode

def trace (p : Placement) (base : Addr) (m : Machine) (perm : Rights) :=
  accessTrace (callCode (message p m).bytes.size) (cpu p base m perm)

theorem run (e : Entry p base m perm) :
    Run p base m (stackSaveTrace base (frameBase m) 13 ++ callTrace .current base)
      (trace p base m perm) (stackRestoreTrace base (frameBase m) 13 ++ returnTrace base (link m)) := by
  have entry := caller e
  have before := matched e
  obtain ⟨out,exec,auth,result,_⟩ := sha_call_path entry
  have boundary : ((cpu p base m perm).pc - (scope p base m).code).toNat ∈ shaStarts := by
    change ((target .current base) - target .current base).toNat ∈ shaStarts
    simpa using sha_entry_boundary
  obtain ⟨t,ran,after,frame⟩ := path e.environment exec auth (call_has_return _)
    (grants before entry exec) boundary before
  have post := returned e before after result frame
  obtain ⟨last,steps,pc,sp,status,saves,mem,kept⟩ := observed_from_callee e.toEntryConditions post
  rw [call_instruction_count] at ran
  have stepsEq : budget (countAt p m) = budget (message p m).bytes.size := by rw [count]
  refine ⟨_,_,last,observed_to_callee e.toEntryConditions,rfl,grants before entry exec,?_,steps,rfl,pc,sp,status,saves,
    resumed_digest e.toEntryConditions post mem,kept⟩
  rw [stepsEq]
  exact ran

private theorem publicRegsAgree (s t : CPU) (pc : s.pc = t.pc)
    (a : s.reg 1 = t.reg 1) (b : s.reg 2 = t.reg 2)
    (c : s.reg 10 = t.reg 10) (d : s.reg 11 = t.reg 11) :
    PublicAgreement (publicRegs entryPublicRegs) s t := by
  refine ⟨pc,?_⟩
  intro x hx
  simp [publicRegs,entryPublicRegs] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact a | exact b | exact c | exact d | rfl

theorem equal (base : Addr) : EqualAt base := by
  intro p a b ra rb ea eb publicData counts
  have ha := matched ea
  have hb := matched eb
  have sp : frameBase a = frameBase b := congrArg (fun sp => sp - 112) publicData.2.1
  have l := caller ea
  have r := caller eb
  have same : SamePublicCall (cpu p base a ra) (cpu p base b rb) (message p a) (message p b) := by
    refine ⟨publicRegsAgree _ _ rfl ((reg1 ha).trans (reg1 hb).symm)
      ((reg2 ha).trans (sp.trans (reg2 hb).symm))
      ((reg10 ha).trans ((congrArg (fun x => x + 704) publicData.2.2.1).trans (reg10 hb).symm))
      ((reg11 ha).trans ((congrArg (fun x => x + 616) publicData.2.2.1).trans (reg11 hb).symm)),
      by rw [count,count,counts],?_⟩
    · unfold inputPayload
      rw [l.offsetValue,r.offsetValue,reg10 ha,reg10 hb,publicData.2.2.1]
      rfl
  have sameTrace : trace p base a ra = trace p base b rb := caller_public_trace _ _ _ _ _ _ _ l r same
  refine ⟨_,_,_,run ea,?_⟩
  rw [sameTrace,sp,publicData.2.2.2]
  exact run eb

#print axioms equal
end Quic.TlsHash.RISCV64.Native
