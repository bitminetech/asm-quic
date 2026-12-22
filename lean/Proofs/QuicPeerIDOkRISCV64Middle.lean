import Proofs.QuicPeerIDOkRISCV64Caller


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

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
    (entry : CallerEntry (shaPC base) c (message p s t) 152)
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


theorem initializedAfter (h : RegistersAgree u d) : Native.Initialized u := by
  intro a hp hn sys
  cases a <;> try contradiction
  all_goals try exact False.elim (sys (by decide))
  case x1 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x1) = some (d.reg 1) := h.gprs 1
    exact ⟨d.reg 1,by simpa only [Option.map_id] using g⟩
  case x2 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x2) = some (d.reg 2) := h.gprs 2
    exact ⟨d.reg 2,by simpa only [Option.map_id] using g⟩
  case x3 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x3) = some (d.reg 3) := h.gprs 3
    exact ⟨d.reg 3,by simpa only [Option.map_id] using g⟩
  case x4 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x4) = some (d.reg 4) := h.gprs 4
    exact ⟨d.reg 4,by simpa only [Option.map_id] using g⟩
  case x5 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x5) = some (d.reg 5) := h.gprs 5
    exact ⟨d.reg 5,by simpa only [Option.map_id] using g⟩
  case x6 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x6) = some (d.reg 6) := h.gprs 6
    exact ⟨d.reg 6,by simpa only [Option.map_id] using g⟩
  case x7 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x7) = some (d.reg 7) := h.gprs 7
    exact ⟨d.reg 7,by simpa only [Option.map_id] using g⟩
  case x8 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x8) = some (d.reg 8) := h.gprs 8
    exact ⟨d.reg 8,by simpa only [Option.map_id] using g⟩
  case x9 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x9) = some (d.reg 9) := h.gprs 9
    exact ⟨d.reg 9,by simpa only [Option.map_id] using g⟩
  case x10 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x10) = some (d.reg 10) := h.gprs 10
    exact ⟨d.reg 10,by simpa only [Option.map_id] using g⟩
  case x11 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x11) = some (d.reg 11) := h.gprs 11
    exact ⟨d.reg 11,by simpa only [Option.map_id] using g⟩
  case x12 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x12) = some (d.reg 12) := h.gprs 12
    exact ⟨d.reg 12,by simpa only [Option.map_id] using g⟩
  case x13 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x13) = some (d.reg 13) := h.gprs 13
    exact ⟨d.reg 13,by simpa only [Option.map_id] using g⟩
  case x14 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x14) = some (d.reg 14) := h.gprs 14
    exact ⟨d.reg 14,by simpa only [Option.map_id] using g⟩
  case x15 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x15) = some (d.reg 15) := h.gprs 15
    exact ⟨d.reg 15,by simpa only [Option.map_id] using g⟩
  case x16 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x16) = some (d.reg 16) := h.gprs 16
    exact ⟨d.reg 16,by simpa only [Option.map_id] using g⟩
  case x17 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x17) = some (d.reg 17) := h.gprs 17
    exact ⟨d.reg 17,by simpa only [Option.map_id] using g⟩
  case x18 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x18) = some (d.reg 18) := h.gprs 18
    exact ⟨d.reg 18,by simpa only [Option.map_id] using g⟩
  case x19 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x19) = some (d.reg 19) := h.gprs 19
    exact ⟨d.reg 19,by simpa only [Option.map_id] using g⟩
  case x20 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x20) = some (d.reg 20) := h.gprs 20
    exact ⟨d.reg 20,by simpa only [Option.map_id] using g⟩
  case x21 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x21) = some (d.reg 21) := h.gprs 21
    exact ⟨d.reg 21,by simpa only [Option.map_id] using g⟩
  case x22 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x22) = some (d.reg 22) := h.gprs 22
    exact ⟨d.reg 22,by simpa only [Option.map_id] using g⟩
  case x23 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x23) = some (d.reg 23) := h.gprs 23
    exact ⟨d.reg 23,by simpa only [Option.map_id] using g⟩
  case x24 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x24) = some (d.reg 24) := h.gprs 24
    exact ⟨d.reg 24,by simpa only [Option.map_id] using g⟩
  case x25 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x25) = some (d.reg 25) := h.gprs 25
    exact ⟨d.reg 25,by simpa only [Option.map_id] using g⟩
  case x26 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x26) = some (d.reg 26) := h.gprs 26
    exact ⟨d.reg 26,by simpa only [Option.map_id] using g⟩
  case x27 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x27) = some (d.reg 27) := h.gprs 27
    exact ⟨d.reg 27,by simpa only [Option.map_id] using g⟩
  case x28 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x28) = some (d.reg 28) := h.gprs 28
    exact ⟨d.reg 28,by simpa only [Option.map_id] using g⟩
  case x29 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x29) = some (d.reg 29) := h.gprs 29
    exact ⟨d.reg 29,by simpa only [Option.map_id] using g⟩
  case x30 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x30) = some (d.reg 30) := h.gprs 30
    exact ⟨d.reg 30,by simpa only [Option.map_id] using g⟩
  case x31 =>
    have g : Option.map (id : Addr → Addr) (u.regs.get? .x31) = some (d.reg 31) := h.gprs 31
    exact ⟨d.reg 31,by simpa only [Option.map_id] using g⟩

theorem updated (g : Entered p base s t) (before : Match (scope p base s t) t c)
    (after : Match (scope p base s t) u d) (r : CallResult c d (message p s t)) :
    collect (view p u).byteAt (digestPtr s) 32 =
      (EthLib.Cryptography.Hash.Sha256.hash32 (collect (view p t).byteAt (buf s + 24) (size p s)).toByteArray).toList := by
  have proof := digestAt_eq c d (message p s t) (by rw [count];have := g.bound;omega) r
  rw [Quic.TlsHash.Bridge.digest_eq] at proof
  change dataBytes p u (digestPtr s) 32 = (EthLib.Cryptography.Hash.Sha256.hash32 (message p s t).bytes).toList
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
  refine ⟨u,safe,?_,?_,?_,Native.saved before.regs after.regs result,initializedAfter after.regs,
    ⟨Native.kept before.regs after.regs result frame.1,after.live.2⟩,updated g before after result⟩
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
    (g : Entered p base s t) (h : Entered p base s' t') (pub : Public p s s') :
    trace p base s t perm = trace p base s' t' r := by
  have ha := matched (perm:=perm) g
  have hb := matched (perm:=r) h
  have sp : stack s = stack s' := congrArg (fun a => a-368) pub.1
  have arg : buf s = buf s' := congrArg (·+112) sp
  have dst : digestPtr s = digestPtr s' := congrArg (·+272) sp
  have left := caller e g
  have right := caller f h
  have same : SamePublicCall (cpu p base t perm) (cpu p base t' r) (message p s t) (message p s' t') := by
    refine ⟨publicRegsAgree _ _ rfl ((reg1Eq g ha).trans (reg1Eq h hb).symm)
      ((reg2Eq g ha).trans (sp.trans (reg2Eq h hb).symm))
      ((reg10Eq g ha).trans (arg.trans (reg10Eq h hb).symm))
      ((reg11Eq g ha).trans (dst.trans (reg11Eq h hb).symm)),by rw [count,count,pub.2.2.2.1],?_⟩
    unfold inputPayload
    rw [left.offsetValue,right.offsetValue,reg10Eq g ha,reg10Eq h hb,arg]
    rfl
  exact caller_public_trace _ _ _ _ _ _ _ left right same

#print axioms middle
#print axioms sameTrace
end Quic.PeerIDOk.RISCV64
