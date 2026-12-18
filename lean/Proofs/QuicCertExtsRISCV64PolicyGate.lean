import Proofs.QuicCertExtsRISCV64Consult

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

def statusPolicyLog (b : Buffers) : List Event :=
  [⟨b.entry + 540,4,[]⟩]

theorem statusPolicyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (statusPolicyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 540) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem statusPolicy (e : Loaded load a) (c : ForPolicy a s 540 d i)
    (status : HasWord s 10 (0)) :
    ∃ t, Runs a (statusPolicyLog a.b) s t ∧ bytes a t = bytes a s ∧ ForPolicy a t 542 d i := by
  have h := c.ready.active
  have p188 : At (a := a) load s 540 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p188 (by decide) (lhs := 10) (rhs := 0) (target := 562)
    .ne 22 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    status rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,
    Bool.false_eq_true,if_false] at q f
  have kept : Kept s (skipStep load.actualEntry 540 s) := .skip
  have live := kept.live (pc := 542) h (by rw [e.link.current];exact f.pc) (h.frame.mem f.frame rfl) h.bank
  refine ⟨skipStep load.actualEntry 540 s,?_,rfl,kept.ready c.ready live,kept.limit _ c.limit⟩
  rw [if_neg (by decide)] at q
  simp only [observe,e.width] at q
  unfold statusPolicyLog;rw [e.link.current];exact q

def answerPolicyLog (b : Buffers)  : List Event :=
  [⟨b.entry + 542,2,[(.read,b.slot .linuxRV 80,8)]⟩,
   ⟨b.entry + 544,4,[]⟩]

theorem answerPolicyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (answerPolicyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 542) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 80,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 544) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem answerPolicy (e : Loaded load a) (c : ForPolicy a s 542 d i)
    {v : Address} (ans : wordAt (bytes a s) (a.b.slot .linuxRV 80) = v) :
    ∃ t, Runs a (answerPolicyLog a.b) s t ∧ bytes a t = bytes a s ∧
      ForPolicy a t (if v = 0 then 562 else 548) d i := by
  have h := c.ready.active
  have g := e.geometry
  have slot := (g.slotInside (off := 80) (n := 8) (by decide) (by decide)).2
  have fit := subvalid g.stack slot
  have p189 : At (a := a) load s 542 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have ptr : frameBase a.b + sign_extend (m := 64) (192 : BitVec 12) = a.b.slot .linuxRV 80 :=
    slotAt a.b 80
  have val : mappedBytes (mapping a s) (a.b.slot .linuxRV 80) 8 = v :=
    (mappedWord (m := bytes a s) fit rfl).trans ans
  obtain ⟨r189,p190⟩ := one_load8 e p189 (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stack 192 rfl
    _ ptr ⟨.inr (.inr (.inr rfl)),(oidGrant g).2.1,.inr (.inr slot)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at r189 p190
  let u190 := regStep load.actualEntry 542 s 5 v
  change At (a := a) load u190 544 at p190
  have value : HasWord u190 5 v := word_set (validReg _ (by decide)) _
  have see := reg2 h.stack
  have at80 : frameBase a.b + 192 = a.b.slot .linuxRV 80 := slotAt a.b 80
  obtain ⟨q,f⟩ := one_branch e p190 (by decide) (lhs := 5) (rhs := 0) (target := 562)
    .eq (18) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (pc_relative _ _ rfl) (by decide)
  have flagEq : decide (v = 0#64) = decide (v = 0) := by
    rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  have save : Kept s u190 := by
    constructor <;> intro v hv <;> exact (hv).regKeep (by decide)
  have path := r189.append (q)
  simp only [observe,e.width,see,at80,List.cons_append,List.nil_append] at path
  have full : Runs a (answerPolicyLog a.b) s (if v = 0 then
      jumpStep load.actualEntry 544 u190 (address load.actualEntry 562) else skipStep load.actualEntry 544 u190) := by
    unfold answerPolicyLog;rw [e.link.current];exact path
  by_cases take : v = 0
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u190 (jumpStep load.actualEntry 544 u190 (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 562) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    exact ⟨_,full,rfl,kept.ready c.ready live,kept.limit _ c.limit⟩
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u190 (skipStep load.actualEntry 544 u190) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 548) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    exact ⟨_,full,rfl,kept.ready c.ready live,kept.limit _ c.limit⟩

end Quic.CertExts.RISCV64
