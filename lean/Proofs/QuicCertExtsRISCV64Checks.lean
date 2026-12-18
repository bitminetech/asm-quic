import Proofs.QuicCertExtsRISCV64Read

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


def wrapperTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 86,4,[]⟩,
   ⟨b.entry + 90,4,[]⟩]

theorem wrapperTagScope (e : Loaded load a) :
    Scoped .linuxRV a.b (wrapperTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 86) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 90) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem wrapperTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 86 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (48#64)) ↔ cond) :
    ∃ t, Runs a (wrapperTagLog a.b) s t ∧ Ready a t (if cond then 562 else 94) i n ∧
      Kept s t ∧ bytes a t = bytes a s ∧ Values t tag first last := by
  have h := c.active
  have p : At (a := a) load s 86 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 48 rfl
  let u := regStep load.actualEntry 86 s 5 48
  change At (a := a) load u 90 at m
  have source : HasWord u 13 (BitVec.ofNat 64 tag) := vals.tagWord.regKeep (by decide)
  have imm : HasWord u 5 (48#64) := word_set (validReg _ (by decide)) _
  have save : Kept s u := by
    constructor <;> intro v hv <;> exact hv.regKeep (by decide)
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 13) (rhs := 5) (target := 562)
    .ne 472 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 tag) ≠ (48#64)) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (wrapperTagLog a.b) s (if cond then
      jumpStep load.actualEntry 90 u (address load.actualEntry 562) else skipStep load.actualEntry 90 u) := by
    unfold wrapperTagLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u (jumpStep load.actualEntry 90 u (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact jump_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u (skipStep load.actualEntry 90 u) := .skip
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact skip_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)

def wrapperStopLog (b : Buffers) : List Event :=
  [⟨b.entry + 94,4,[]⟩]

theorem wrapperStopScope (e : Loaded load a) :
    Scoped .linuxRV a.b (wrapperStopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 94) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem wrapperStop (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 94 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 last) ≠ (BitVec.ofNat 64 (a.b.start+a.input.size))) ↔ cond) :
    ∃ t, Runs a (wrapperStopLog a.b) s t ∧ Ready a t (if cond then 562 else 98) i n ∧
      Kept s t ∧ bytes a t = bytes a s ∧ Values t tag first last := by
  have h := c.active
  have p : At (a := a) load s 94 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 15) (rhs := 19) (target := 562)
    .ne 468 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    vals.lastWord c.stop rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 last) ≠ (BitVec.ofNat 64 (a.b.start+a.input.size))) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (wrapperStopLog a.b) s (if cond then
      jumpStep load.actualEntry 94 s (address load.actualEntry 562) else skipStep load.actualEntry 94 s) := by
    unfold wrapperStopLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept s (jumpStep load.actualEntry 94 s (address load.actualEntry 562)) := .jump
    have kept := preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact jump_keeps vals.tagWord (by decide) (by decide)
    · exact jump_keeps vals.firstWord (by decide) (by decide)
    · exact jump_keeps vals.lastWord (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept s (skipStep load.actualEntry 94 s) := .skip
    have kept := preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact skip_keeps vals.tagWord (by decide) (by decide)
    · exact skip_keeps vals.firstWord (by decide) (by decide)
    · exact skip_keeps vals.lastWord (by decide) (by decide)

def loopEndLog (b : Buffers) : List Event :=
  [⟨b.entry + 100,4,[]⟩]

theorem loopEndScope (e : Loaded load a) :
    Scoped .linuxRV a.b (loopEndLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem loopEnd (e : Loaded load a) {i n : Nat}
    (c : Ready a s 100 i n)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 i) = (BitVec.ofNat 64 (a.b.start+a.input.size))) ↔ cond) :
    ∃ t, Runs a (loopEndLog a.b) s t ∧ Ready a t (if cond then 552 else 104) i n ∧
      Kept s t ∧ bytes a t = bytes a s := by
  have h := c.active
  have p : At (a := a) load s 100 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 18) (rhs := 19) (target := 552)
    .eq 452 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.pos c.stop rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 i) = (BitVec.ofNat 64 (a.b.start+a.input.size))) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (loopEndLog a.b) s (if cond then
      jumpStep load.actualEntry 100 s (address load.actualEntry 552) else skipStep load.actualEntry 100 s) := by
    unfold loopEndLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept s (jumpStep load.actualEntry 100 s (address load.actualEntry 552)) := .jump
    have kept := preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl⟩
    · rw [e.link.current]; exact f.pc
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept s (skipStep load.actualEntry 100 s) := .skip
    have kept := preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl⟩
    · rw [e.link.current]; exact f.pc


end Quic.CertExts.RISCV64
