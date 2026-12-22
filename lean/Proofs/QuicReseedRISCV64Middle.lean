import Proofs.QuicReseedRISCV64Caller


noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Native (Match inside)
attribute [local irreducible] Crypto.RISCV64.image callCode
variable {c d : CPU}

theorem grants (g : Entered p base s t) (h : Match (scope p base s t) t c)
    (entry : CallerEntry (shaPC base) c (message p s t) 88)
    (execution : ImageExecution (shaPC base) c (callCode (message p s t).bytes.size) d) :
    ∀ a ∈ accessTrace (callCode (message p s t).bytes.size) c, Native.GrantAt (scope p base s t) a := by
  intro a ha
  have safe := borrowed_access_safe entry execution a ha
  cases a with
  | fetch => trivial
  | read a w =>
    intro i hi
    have hit := safe.1 _ ⟨i,hi,rfl⟩
    simp only [Crypto.Baseline.BorrowScope.protected,callBorrow,callerInput,callerOutput,callerStack,
      reg10Eq g h,reg11Eq g h,baseEq g h] at hit
    exact hit
  | write a w =>
    intro i hi
    have hit := safe.2.1 _ ⟨i,hi,rfl⟩
    simp only [callBorrow,callerOutput,callerStack,reg11Eq g h,baseEq g h] at hit
    exact hit


theorem little (p : Placement) (s : Machine) : LittleEndian (rd p s) (view p s).byteAt :=
  fun a i hi => mapped_octet _ a i hi

theorem updated (g : Entered p base s t) (before : Match (scope p base s t) t c)
    (after : Match (scope p base s t) u d) (r : CallResult c d (message p s t)) :
    Updated (view p s).byteAt (view p u).byteAt (key s) (entropy s) := by
  have proof := digestAt_eq c d (message p s t) (by rw [count];decide) r
  rw [Quic.TlsHash.Bridge.digest_eq] at proof
  unfold Updated update
  rw [← g.packed.payload (little _ _) (little _ _)]
  change dataBytes p u (key s) 32 = (EthLib.Cryptography.Hash.Sha256.hash32 (message p s t).bytes).toList
  rw [← proof,← reg11Eq g before]
  apply List.ext_getElem
  · simp [dataBytes]
  · intro i hi hj
    simp [dataBytes,digestAt,Crypto.ARM64.Imported.memoryBytes32,show
      (view p u).byteAt = d.mem.read8 from funext after.mirror]

def trace (p : Placement) (base : Address) (s t : Machine) (perm : Native.Rights) :=
  accessTrace (callCode (message p s t).bytes.size) (cpu p base t perm)

theorem middle (e : Entry p base s perm) (g : Entered p base s t) :
    ∃ u, HashRun p base s t (trace p base s t perm) u := by
  have entry := caller e g
  have before := matched (perm:=perm) g
  obtain ⟨out,exec,auth,result,_⟩ := sha_call_path entry
  have boundary : ((cpu p base t perm).pc - (scope p base s t).code).toNat ∈ shaStarts := by
    change (shaPC base - shaPC base).toNat ∈ shaStarts
    simpa using sha_entry_boundary
  have safe := grants g before entry exec
  obtain ⟨u,ran,after,frame⟩ := Native.path (e.lease _ g.frame).environment exec auth
    (call_has_return _) safe boundary before
  rw [call_instruction_count] at ran
  refine ⟨u,safe,?_,?_,?_,updated g before after result,Native.kept before.regs after.regs result frame.1,after.live.2⟩
  · unfold trace
    rw [count] at ran ⊢
    exact ran
  · rw [after.regs.pc,result.pc,reg1Eq g before]
  · rw [Native.x2 after.regs,result.sp,reg2Eq g before]

private theorem publicRegsAgree (s t : CPU) (pc : s.pc = t.pc)
    (a : s.reg 1 = t.reg 1) (b : s.reg 2 = t.reg 2)
    (c : s.reg 10 = t.reg 10) (d : s.reg 11 = t.reg 11) :
    PublicAgreement (publicRegs entryPublicRegs) s t := by
  refine ⟨pc,?_⟩
  intro x hx
  simp [publicRegs,entryPublicRegs] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact a | exact b | exact c | exact d | rfl

theorem sameTrace {s' t' : Machine} {r : Native.Rights}
    (e : Entry p base s perm) (f : Entry p base s' r)
    (g : Entered p base s t) (h : Entered p base s' t') (pub : Public s s') :
    trace p base s t perm = trace p base s' t' r := by
  have ha := matched (perm:=perm) g
  have hb := matched (perm:=r) h
  have sp : stack s = stack s' := congrArg (fun a => a-208) pub.1
  have arg : block s = block s' := congrArg (·+112) sp
  have dst : key s = key s' := congrArg (·+224) pub.2.1
  have left := caller e g
  have right := caller f h
  have same : SamePublicCall (cpu p base t perm) (cpu p base t' r) (message p s t) (message p s' t') := by
    refine ⟨publicRegsAgree _ _ rfl ((reg1Eq g ha).trans (reg1Eq h hb).symm)
      ((reg2Eq g ha).trans (sp.trans (reg2Eq h hb).symm))
      ((reg10Eq g ha).trans (arg.trans (reg10Eq h hb).symm))
      ((reg11Eq g ha).trans (dst.trans (reg11Eq h hb).symm)),by rw [count,count],?_⟩
    unfold inputPayload
    rw [left.offsetValue,right.offsetValue,reg10Eq g ha,reg10Eq h hb,arg]
    rfl
  exact caller_public_trace _ _ _ _ _ _ _ left right same

#print axioms middle
#print axioms sameTrace
end Quic.Reseed.RISCV64
