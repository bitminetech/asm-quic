import Proofs.QuicCertExtsRISCV64Search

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



structure Selected (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) (j old len : Nat) : Prop where
  search : Searching a s pc d j
  offset : HasWord s 6 (BitVec.ofNat 64 old)
  lengthWord : HasWord s 7 (BitVec.ofNat 64 len)

structure Comparing (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) (j old k : Nat) : Prop where
  search : Searching a s pc d j
  left : HasWord s 6 (inputAt a.b old)
  right : HasWord s 7 (inputAt a.b d.pos)
  index : HasWord s 28 (BitVec.ofNat 64 k)

structure Compared (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) (j old k : Nat)
    (x y : UInt8) : Prop where
  cmp : Comparing a s pc d j old k
  xWord : HasWord s 29 (x.toBitVec.setWidth 64)
  yWord : HasWord s 30 (y.toBitVec.setWidth 64)

variable {d : Target} {j old len k : Nat} {x y : UInt8}

theorem octetNe (x y : UInt8) :
    (x.toBitVec.setWidth 64 ≠ y.toBitVec.setWidth 64) ↔ x ≠ y := by
  refine not_congr ⟨fun h => ?_,fun h => by rw [h]⟩
  apply UInt8.toNat_inj.mp
  have xlt := x.toBitVec.isLt
  have ylt := y.toBitVec.isLt
  change x.toBitVec.toNat = y.toBitVec.toNat
  have eq := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at eq
  omega

def rowEndLog (b : Buffers) : List Event :=
  [⟨b.entry + 248,4,[]⟩]

theorem rowEndScope (e : Loaded load a) :
    Scoped .linuxRV a.b (rowEndLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rowEnd (e : Loaded load a) (c : Searching a s 248 d j)
    (lt : j ≤ d.count) (cap : d.count ≤ 292) :
    ∃ t, Runs a (rowEndLog a.b) s t ∧ bytes a t = bytes a s ∧
      Searching a t (if j = d.count then 302 else 252) d j := by
  have r := c
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((rowAt .linuxRV a.b j) = (a.b.slot .linuxRV (96+4*d.count))) = decide (j = d.count) := by
    exact decide_eq_decide.mpr (rowEq .linuxRV a.b lt cap)
  have p : At (a := a) load s 248 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 5) (rhs := 22) (target := 302)
    .eq (54) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    r.index b0.table rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (rowEndLog a.b) s (if j = d.count then
      jumpStep load.actualEntry 248 s (address load.actualEntry 302) else skipStep load.actualEntry 248 s) := by
    unfold rowEndLog; rw [e.link.current];exact q
  by_cases take : j = d.count
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have kept : Kept s (jumpStep load.actualEntry 248 s (address load.actualEntry 302)) := .jump
    have live := kept.live (pc := 302) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,held,?_⟩
    · exact jump_keeps (r.index) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have kept : Kept s (skipStep load.actualEntry 248 s ) := .skip
    have live := kept.live (pc := 252) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,held,?_⟩
    · exact skip_keeps (r.index) (by decide) (by decide)

def skipLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 262,4,[]⟩]

theorem skipLengthScope (e : Loaded load a) :
    Scoped .linuxRV a.b (skipLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 262) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipLength (e : Loaded load a) (c : Selected a s 262 d j old len)
    (small : len ≤ 2048) (limit : d.width ≤ 2048) :
    ∃ t, Runs a (skipLengthLog a.b) s t ∧ bytes a t = bytes a s ∧
      Selected a t (if len ≠ d.width then 248 else 266) d j old len := by
  have r := c.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((BitVec.ofNat 64 len) ≠ (BitVec.ofNat 64 d.width)) = decide (len ≠ d.width) := by
    exact decide_eq_decide.mpr (not_congr (natWord (by omega) (by omega)))
  have p : At (a := a) load s 262 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 7) (rhs := 24) (target := 248)
    .ne (-14) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.lengthWord key.measured.widthWord rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (skipLengthLog a.b) s (if len ≠ d.width then
      jumpStep load.actualEntry 262 s (address load.actualEntry 248) else skipStep load.actualEntry 262 s) := by
    unfold skipLengthLog; rw [e.link.current];exact q
  by_cases take : len ≠ d.width
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have kept : Kept s (jumpStep load.actualEntry 262 s (address load.actualEntry 248)) := .jump
    have live := kept.live (pc := 248) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,⟨held,?_⟩,?_,?_⟩
    · exact jump_keeps (r.index) (by decide) (by decide)
    · exact jump_keeps (c.offset) (by decide) (by decide)
    · exact jump_keeps (c.lengthWord) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have kept : Kept s (skipStep load.actualEntry 262 s ) := .skip
    have live := kept.live (pc := 266) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,⟨held,?_⟩,?_,?_⟩
    · exact skip_keeps (r.index) (by decide) (by decide)
    · exact skip_keeps (c.offset) (by decide) (by decide)
    · exact skip_keeps (c.lengthWord) (by decide) (by decide)

def unequalLog (b : Buffers) : List Event :=
  [⟨b.entry + 290,4,[]⟩]

theorem unequalScope (e : Loaded load a) :
    Scoped .linuxRV a.b (unequalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 290) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unequal (e : Loaded load a) (c : Compared a s 290 d j old k x y) :
    ∃ t, Runs a (unequalLog a.b) s t ∧ bytes a t = bytes a s ∧
      Compared a t (if x ≠ y then 248 else 294) d j old k x y := by
  have r := c.cmp.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((x.toBitVec.setWidth 64) ≠ (y.toBitVec.setWidth 64)) = decide (x ≠ y) := by
    exact decide_eq_decide.mpr (octetNe x y)
  have p : At (a := a) load s 290 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 29) (rhs := 30) (target := 248)
    .ne (-42) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.xWord c.yWord rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (unequalLog a.b) s (if x ≠ y then
      jumpStep load.actualEntry 290 s (address load.actualEntry 248) else skipStep load.actualEntry 290 s) := by
    unfold unequalLog; rw [e.link.current];exact q
  by_cases take : x ≠ y
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have kept : Kept s (jumpStep load.actualEntry 290 s (address load.actualEntry 248)) := .jump
    have live := kept.live (pc := 248) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,⟨⟨held,?_⟩,?_,?_,?_⟩,?_,?_⟩
    · exact jump_keeps (r.index) (by decide) (by decide)
    · exact jump_keeps (c.cmp.left) (by decide) (by decide)
    · exact jump_keeps (c.cmp.right) (by decide) (by decide)
    · exact jump_keeps (c.cmp.index) (by decide) (by decide)
    · exact jump_keeps (c.xWord) (by decide) (by decide)
    · exact jump_keeps (c.yWord) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have kept : Kept s (skipStep load.actualEntry 290 s ) := .skip
    have live := kept.live (pc := 294) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,⟨⟨held,?_⟩,?_,?_,?_⟩,?_,?_⟩
    · exact skip_keeps (r.index) (by decide) (by decide)
    · exact skip_keeps (c.cmp.left) (by decide) (by decide)
    · exact skip_keeps (c.cmp.right) (by decide) (by decide)
    · exact skip_keeps (c.cmp.index) (by decide) (by decide)
    · exact skip_keeps (c.xWord) (by decide) (by decide)
    · exact skip_keeps (c.yWord) (by decide) (by decide)

def moreBytesLog (b : Buffers) : List Event :=
  [⟨b.entry + 296,4,[]⟩]

theorem moreBytesScope (e : Loaded load a) :
    Scoped .linuxRV a.b (moreBytesLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 296) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreBytes (e : Loaded load a) (c : Comparing a s 296 d j old k)
    (small : k ≤ d.width) (limit : d.width ≤ 2048) :
    ∃ t, Runs a (moreBytesLog a.b) s t ∧ bytes a t = bytes a s ∧
      Comparing a t (if k < d.width then 274 else 300) d j old k := by
  have r := c.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((BitVec.ofNat 64 k).toNat < (BitVec.ofNat 64 d.width).toNat) = decide (k < d.width) := by
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega : d.width < 2^64)]
  have p : At (a := a) load s 296 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_bltu e p (by decide) (lhs := 28) (rhs := 24) (target := 274)
    (-22) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.index key.measured.widthWord rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (moreBytesLog a.b) s (if k < d.width then
      jumpStep load.actualEntry 296 s (address load.actualEntry 274) else skipStep load.actualEntry 296 s) := by
    unfold moreBytesLog; rw [e.link.current];exact q
  by_cases take : k < d.width
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have kept : Kept s (jumpStep load.actualEntry 296 s (address load.actualEntry 274)) := .jump
    have live := kept.live (pc := 274) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,⟨held,?_⟩,?_,?_,?_⟩
    · exact jump_keeps (r.index) (by decide) (by decide)
    · exact jump_keeps (c.left) (by decide) (by decide)
    · exact jump_keeps (c.right) (by decide) (by decide)
    · exact jump_keeps (c.index) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have kept : Kept s (skipStep load.actualEntry 296 s ) := .skip
    have live := kept.live (pc := 300) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    have held := look.keep kept live
    refine ⟨_,full,rfl,⟨held,?_⟩,?_,?_,?_⟩
    · exact skip_keeps (r.index) (by decide) (by decide)
    · exact skip_keeps (c.left) (by decide) (by decide)
    · exact skip_keeps (c.right) (by decide) (by decide)
    · exact skip_keeps (c.index) (by decide) (by decide)

end Quic.CertExts.RISCV64
