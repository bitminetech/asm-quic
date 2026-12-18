import Proofs.QuicCertExtsRISCV64Checks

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


def itemTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 136,4,[]⟩,
   ⟨b.entry + 140,4,[]⟩]

theorem itemTagScope (e : Loaded load a) :
    Scoped .linuxRV a.b (itemTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem itemTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 136 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (48#64)) ↔ cond) :
    ∃ t, Runs a (itemTagLog a.b) s t ∧ Ready a t (if cond then 562 else 144) i n ∧
      Kept s t ∧ bytes a t = bytes a s ∧ Values t tag first last := by
  have h := c.active
  have p : At (a := a) load s 136 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 48 rfl
  let u := regStep load.actualEntry 136 s 5 48
  change At (a := a) load u 140 at m
  have source : HasWord u 13 (BitVec.ofNat 64 tag) := vals.tagWord.regKeep (by decide)
  have imm : HasWord u 5 (48#64) := word_set (validReg _ (by decide)) _
  have save : Kept s u := by
    constructor <;> intro v hv <;> exact hv.regKeep (by decide)
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 13) (rhs := 5) (target := 562)
    .ne 422 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 tag) ≠ (48#64)) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (itemTagLog a.b) s (if cond then
      jumpStep load.actualEntry 140 u (address load.actualEntry 562) else skipStep load.actualEntry 140 u) := by
    unfold itemTagLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u (jumpStep load.actualEntry 140 u (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact jump_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u (skipStep load.actualEntry 140 u) := .skip
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact skip_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)

def oidTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 180,4,[]⟩,
   ⟨b.entry + 182,4,[]⟩]

theorem oidTagScope (e : Loaded load a) :
    Scoped .linuxRV a.b (oidTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 182) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem oidTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 180 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (6#64)) ↔ cond) :
    ∃ t, Runs a (oidTagLog a.b) s t ∧ Ready a t (if cond then 562 else 186) i n ∧
      Kept s t ∧ bytes a t = bytes a s ∧ Values t tag first last := by
  have h := c.active
  have p : At (a := a) load s 180 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 6 rfl
  let u := regStep load.actualEntry 180 s 5 6
  change At (a := a) load u 182 at m
  have source : HasWord u 13 (BitVec.ofNat 64 tag) := vals.tagWord.regKeep (by decide)
  have imm : HasWord u 5 (6#64) := word_set (validReg _ (by decide)) _
  have save : Kept s u := by
    constructor <;> intro v hv <;> exact hv.regKeep (by decide)
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 13) (rhs := 5) (target := 562)
    .ne 380 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 tag) ≠ (6#64)) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (oidTagLog a.b) s (if cond then
      jumpStep load.actualEntry 182 u (address load.actualEntry 562) else skipStep load.actualEntry 182 u) := by
    unfold oidTagLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u (jumpStep load.actualEntry 182 u (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact jump_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u (skipStep load.actualEntry 182 u) := .skip
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact skip_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)

def fieldTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 334,2,[]⟩,
   ⟨b.entry + 336,4,[]⟩]

theorem fieldTagScope (e : Loaded load a) :
    Scoped .linuxRV a.b (fieldTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 334) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem fieldTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 334 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (1#64)) ↔ cond) :
    ∃ t, Runs a (fieldTagLog a.b) s t ∧ Ready a t (if cond then 398 else 340) i n ∧
      Kept s t ∧ bytes a t = bytes a s ∧ Values t tag first last ∧ HasWord t 5 1 := by
  have h := c.active
  have p : At (a := a) load s 334 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep load.actualEntry 334 s 5 1
  change At (a := a) load u 336 at m
  have source : HasWord u 13 (BitVec.ofNat 64 tag) := vals.tagWord.regKeep (by decide)
  have imm : HasWord u 5 (1#64) := word_set (validReg _ (by decide)) _
  have save : Kept s u := by
    constructor <;> intro v hv <;> exact hv.regKeep (by decide)
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 13) (rhs := 5) (target := 398)
    .ne 62 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 tag) ≠ (1#64)) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (fieldTagLog a.b) s (if cond then
      jumpStep load.actualEntry 336 u (address load.actualEntry 398) else skipStep load.actualEntry 336 u) := by
    unfold fieldTagLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u (jumpStep load.actualEntry 336 u (address load.actualEntry 398)) := .jump
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩,?_⟩
    · rw [e.link.current]; exact f.pc
    · exact jump_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps imm (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u (skipStep load.actualEntry 336 u) := .skip
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩,?_⟩
    · rw [e.link.current]; exact f.pc
    · exact skip_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps imm (by decide) (by decide)

def dataTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 398,2,[]⟩,
   ⟨b.entry + 400,4,[]⟩]

theorem dataTagScope (e : Loaded load a) :
    Scoped .linuxRV a.b (dataTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 398) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 400) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dataTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 398 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (4#64)) ↔ cond) :
    ∃ t, Runs a (dataTagLog a.b) s t ∧ Ready a t (if cond then 562 else 404) i n ∧
      Kept s t ∧ bytes a t = bytes a s ∧ Values t tag first last := by
  have h := c.active
  have p : At (a := a) load s 398 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 4 rfl
  let u := regStep load.actualEntry 398 s 5 4
  change At (a := a) load u 400 at m
  have source : HasWord u 13 (BitVec.ofNat 64 tag) := vals.tagWord.regKeep (by decide)
  have imm : HasWord u 5 (4#64) := word_set (validReg _ (by decide)) _
  have save : Kept s u := by
    constructor <;> intro v hv <;> exact hv.regKeep (by decide)
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 13) (rhs := 5) (target := 562)
    .ne 162 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    source imm rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 tag) ≠ (4#64)) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (dataTagLog a.b) s (if cond then
      jumpStep load.actualEntry 400 u (address load.actualEntry 562) else skipStep load.actualEntry 400 u) := by
    unfold dataTagLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u (jumpStep load.actualEntry 400 u (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact jump_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u (skipStep load.actualEntry 400 u) := .skip
    have kept := save.chain preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact skip_keeps (vals.tagWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.firstWord.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (vals.lastWord.regKeep (by decide)) (by decide) (by decide)

def dataStopLog (b : Buffers) : List Event :=
  [⟨b.entry + 404,4,[]⟩]

theorem dataStopScope (e : Loaded load a) :
    Scoped .linuxRV a.b (dataStopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 404) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dataStop (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 404 i n) (vals : Values s tag first last)
    {limit : Address} (lim : HasWord s 20 (limit))
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 last) ≠ limit) ↔ cond) :
    ∃ t, Runs a (dataStopLog a.b) s t ∧ Ready a t (if cond then 562 else 408) i n ∧
      Kept s t ∧ bytes a t = bytes a s ∧ Values t tag first last := by
  have h := c.active
  have p : At (a := a) load s 404 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 15) (rhs := 20) (target := 562)
    .ne 158 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    vals.lastWord lim rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide ((BitVec.ofNat 64 last) ≠ limit) = decide cond := decide_eq_decide.mpr check
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have path := q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (dataStopLog a.b) s (if cond then
      jumpStep load.actualEntry 404 s (address load.actualEntry 562) else skipStep load.actualEntry 404 s) := by
    unfold dataStopLog
    rw [e.link.current]
    exact path
  by_cases take : cond
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept s (jumpStep load.actualEntry 404 s (address load.actualEntry 562)) := .jump
    have kept := preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact jump_keeps vals.tagWord (by decide) (by decide)
    · exact jump_keeps vals.firstWord (by decide) (by decide)
    · exact jump_keeps vals.lastWord (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept s (skipStep load.actualEntry 404 s) := .skip
    have kept := preserved
    refine ⟨_,full,kept.ready c (kept.live h ?_ (h.frame.mem f.frame rfl) h.bank),kept,rfl,⟨?_,?_,?_⟩⟩
    · rw [e.link.current]; exact f.pc
    · exact skip_keeps vals.tagWord (by decide) (by decide)
    · exact skip_keeps vals.firstWord (by decide) (by decide)
    · exact skip_keeps vals.lastWord (by decide) (by decide)


end Quic.CertExts.RISCV64
