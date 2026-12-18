import Proofs.QuicCertExtsRISCV64Insert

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
theorem Posted.keep {pc off : Nat} (c : Posted a s off d i start critical)
    (kept : Kept s t) (live : Live a t pc)
    (lo : HasWord t 14 (BitVec.ofNat 64 start)) (hi : HasWord t 15 (BitVec.ofNat 64 d.stop)) :
    Posted a t pc d i start critical :=
  ⟨kept.ready c.ready live,kept.limit _ c.limit,kept.oid _ c.first,kept.width _ c.widthWord,
    kept.packed _ c.packedWord,kept.critical _ c.criticalWord,lo,hi⟩

theorem lui153 (e : Loaded load a) (h : At (a := a) load s 424) :
    Runs a [observe (address load.actualEntry 424) 424 s] s
        (regStep load.actualEntry 424 s 5 136318976) ∧
      At (a := a) load (regStep load.actualEntry 424 s 5 136318976) 428 := by
  apply one_reg e h (by decide) (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt 424)) =
      .UTYPE (33281,r 5,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 5 (validReg _ (by decide)) _]
  rfl


def hostLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 418,2,[]⟩,
   ⟨b.entry + 420,4,[]⟩]

theorem hostLengthScope (e : Loaded load a) :
    Scoped .linuxRV a.b (hostLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 418) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hostLength (e : Loaded load a) (c : Posted a s 418 d i start critical) (len : d.width ≤ 2048) :
    ∃ t, Runs a (hostLengthLog a.b) s t ∧ bytes a t = bytes a s ∧
      Posted a t (if d.width ≠ 10 then 490 else 424) d i start critical := by
  have h := c.ready.active
  have cmp : (BitVec.ofNat 64 d.width ≠ 10#64) ↔ d.width ≠ 10 :=
    not_congr (natWord (j := 10) (by omega) (by decide))
  have p151 : At (a := a) load s 418 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r151,p152⟩ := one_addi e p151 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (10) rfl
  let u152 := regStep load.actualEntry 418 s 5 (10)
  change At (a := a) load u152 420 at p152
  have src : HasWord u152 24 (BitVec.ofNat 64 d.width) := (c.widthWord).regKeep (by decide)
  have imm : HasWord u152 5 (10#64) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e p152 (by decide) (lhs := 24) (rhs := 5) (target := 490)
    .ne (70) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    src imm rfl (pc_relative _ _ rfl) (by decide)
  have flagEq : decide (BitVec.ofNat 64 d.width ≠ 10#64) = decide (d.width ≠ 10) := by
    exact decide_eq_decide.mpr cmp
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  have save : Kept s u152 := by
    constructor <;> intro v hv <;> exact (hv).regKeep (by decide)
  have path := r151.append (q)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (hostLengthLog a.b) s (if d.width ≠ 10 then
      jumpStep load.actualEntry 420 u152 (address load.actualEntry 490) else skipStep load.actualEntry 420 u152) := by
    unfold hostLengthLog;rw [e.link.current];exact path
  by_cases take : d.width ≠ 10
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u152 (jumpStep load.actualEntry 420 u152 (address load.actualEntry 490)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 490) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact jump_keeps ((c.lo).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.hi).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u152 (skipStep load.actualEntry 420 u152) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 424) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact skip_keeps ((c.lo).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.hi).regKeep (by decide)) (by decide) (by decide)

def hostSuffixLog (b : Buffers) : List Event :=
  [⟨b.entry + 424,4,[]⟩,
   ⟨b.entry + 428,4,[]⟩,
   ⟨b.entry + 432,4,[]⟩,
   ⟨b.entry + 434,4,[]⟩,
   ⟨b.entry + 438,2,[]⟩,
   ⟨b.entry + 440,4,[]⟩,
   ⟨b.entry + 444,4,[]⟩]

theorem hostSuffixScope (e : Loaded load a) :
    Scoped .linuxRV a.b (hostSuffixLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 432) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 434) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 438) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 440) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hostSuffix (e : Loaded load a) (c : Posted a s 424 d i start critical) :
    ∃ t, Runs a (hostSuffixLog a.b) s t ∧ bytes a t = bytes a s ∧
      Posted a t (if d.suffix ≠ 73185158820921601#64 then 490 else 448) d i start critical := by
  have h := c.ready.active
  have p153 : At (a := a) load s 424 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r153,p154⟩ := lui153 e p153
  let u154 := regStep load.actualEntry 424 s 5 (136318976)
  change At (a := a) load u154 428 at p154
  have lhs154 : HasWord u154 5 (136318976) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r154,p155⟩ := one_addi e p154 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs154 ((-995)) rfl
  let u155 := regStep load.actualEntry 428 u154 5 (136317981)
  change At (a := a) load u155 432 at p155
  have lhs155 : HasWord u155 5 (136317981) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r155,p156⟩ := one_slli e p155 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs155 ((12)) rfl
  let u156 := regStep load.actualEntry 432 u155 5 (558358450176)
  change At (a := a) load u156 434 at p156
  have lhs156 : HasWord u156 5 (558358450176) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r156,p157⟩ := one_addi e p156 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs156 ((301)) rfl
  let u157 := regStep load.actualEntry 434 u156 5 (558358450477)
  change At (a := a) load u157 438 at p157
  have lhs157 : HasWord u157 5 (558358450477) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r157,p158⟩ := one_slli e p157 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs157 ((17)) rfl
  let u158 := regStep load.actualEntry 438 u157 5 (73185158820921344)
  change At (a := a) load u158 440 at p158
  have lhs158 : HasWord u158 5 (73185158820921344) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r158,p159⟩ := one_addi e p158 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs158 ((257)) rfl
  let u159 := regStep load.actualEntry 440 u158 5 (73185158820921601)
  change At (a := a) load u159 444 at p159
  have src : HasWord u159 26 (d.suffix) := ((((((c.packedWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have imm : HasWord u159 5 (73185158820921601#64) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e p159 (by decide) (lhs := 26) (rhs := 5) (target := 490)
    .ne (46) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    src imm rfl (pc_relative _ _ rfl) (by decide)
  have flagEq : decide (d.suffix ≠ 73185158820921601#64) = decide (d.suffix ≠ 73185158820921601#64) := by
    rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  have save : Kept s u159 := by
    constructor <;> intro v hv <;> exact ((((((hv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have path := r153.append (r154.append (r155.append (r156.append (r157.append (r158.append (q))))))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (hostSuffixLog a.b) s (if d.suffix ≠ 73185158820921601#64 then
      jumpStep load.actualEntry 444 u159 (address load.actualEntry 490) else skipStep load.actualEntry 444 u159) := by
    unfold hostSuffixLog;rw [e.link.current];exact path
  by_cases take : d.suffix ≠ 73185158820921601#64
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u159 (jumpStep load.actualEntry 444 u159 (address load.actualEntry 490)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 490) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact jump_keeps (((((((c.lo).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((((((c.hi).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u159 (skipStep load.actualEntry 444 u159) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 448) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact skip_keeps (((((((c.lo).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((((((c.hi).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)

def optionalLog (b : Buffers) : List Event :=
  [⟨b.entry + 490,4,[]⟩]

theorem optionalScope (e : Loaded load a) :
    Scoped .linuxRV a.b (optionalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 490) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem optional (e : Loaded load a) (c : Posted a s 490 d i start critical) :
    ∃ t, Runs a (optionalLog a.b) s t ∧ bytes a t = bytes a s ∧
      Posted a t (if critical = false then 548 else 494) d i start critical := by
  have h := c.ready.active
  have p173 : At (a := a) load s 490 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p173 (by decide) (lhs := 25) (rhs := 0) (target := 548)
    .eq (58) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    c.criticalWord rfl rfl (pc_relative _ _ rfl) (by decide)
  have flagEq : decide ((if critical then (1 : Address) else 0) = 0#64) = decide (critical = false) := by
    cases critical <;> rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (optionalLog a.b) s (if critical = false then
      jumpStep load.actualEntry 490 s (address load.actualEntry 548) else skipStep load.actualEntry 490 s) := by
    unfold optionalLog;rw [e.link.current];exact path
  by_cases take : critical = false
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept s (jumpStep load.actualEntry 490 s (address load.actualEntry 548)) := .jump
    have kept := preserved
    have live := kept.live (pc := 548) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact jump_keeps (c.lo) (by decide) (by decide)
    · exact jump_keeps (c.hi) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept s (skipStep load.actualEntry 490 s) := .skip
    have kept := preserved
    have live := kept.live (pc := 494) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact skip_keeps (c.lo) (by decide) (by decide)
    · exact skip_keeps (c.hi) (by decide) (by decide)

def standardLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 494,2,[]⟩,
   ⟨b.entry + 496,4,[]⟩]

theorem standardLengthScope (e : Loaded load a) :
    Scoped .linuxRV a.b (standardLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 494) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 496) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem standardLength (e : Loaded load a) (c : Posted a s 494 d i start critical) (len : d.width ≤ 2048) :
    ∃ t, Runs a (standardLengthLog a.b) s t ∧ bytes a t = bytes a s ∧
      Posted a t (if d.width ≠ 3 then 562 else 500) d i start critical := by
  have h := c.ready.active
  have cmp : (BitVec.ofNat 64 d.width ≠ 3#64) ↔ d.width ≠ 3 :=
    not_congr (natWord (j := 3) (by omega) (by decide))
  have p174 : At (a := a) load s 494 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r174,p175⟩ := one_addi e p174 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (3) rfl
  let u175 := regStep load.actualEntry 494 s 5 (3)
  change At (a := a) load u175 496 at p175
  have src : HasWord u175 24 (BitVec.ofNat 64 d.width) := (c.widthWord).regKeep (by decide)
  have imm : HasWord u175 5 (3#64) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e p175 (by decide) (lhs := 24) (rhs := 5) (target := 562)
    .ne (66) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    src imm rfl (pc_relative _ _ rfl) (by decide)
  have flagEq : decide (BitVec.ofNat 64 d.width ≠ 3#64) = decide (d.width ≠ 3) := by
    exact decide_eq_decide.mpr cmp
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  have save : Kept s u175 := by
    constructor <;> intro v hv <;> exact (hv).regKeep (by decide)
  have path := r174.append (q)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (standardLengthLog a.b) s (if d.width ≠ 3 then
      jumpStep load.actualEntry 496 u175 (address load.actualEntry 562) else skipStep load.actualEntry 496 u175) := by
    unfold standardLengthLog;rw [e.link.current];exact path
  by_cases take : d.width ≠ 3
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u175 (jumpStep load.actualEntry 496 u175 (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 562) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact jump_keeps ((c.lo).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((c.hi).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u175 (skipStep load.actualEntry 496 u175) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 500) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact skip_keeps ((c.lo).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((c.hi).regKeep (by decide)) (by decide) (by decide)

end Quic.CertExts.RISCV64
