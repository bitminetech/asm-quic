import Proofs.QuicCertExtsRISCV64Identify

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

theorem byteOffset (b : Buffers) (i j : Nat) :
    inputAt b i + BitVec.ofNat 64 j = inputAt b (i+j) := by
  unfold inputAt;rw [BitVec.ofNat_add,BitVec.add_assoc]

def firstHostLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 448,4,[]⟩,
   ⟨b.entry + 452,4,[(.read,inputAt b d.pos,1)]⟩,
   ⟨b.entry + 456,4,[]⟩,
   ⟨b.entry + 460,4,[]⟩]

theorem firstHostScope (e : Loaded load a) {d : Target} (fit : d.pos < a.b.extent) :
    Scoped .linuxRV a.b (firstHostLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b d.pos,1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem firstHost (e : Loaded load a) {x : UInt8} (c : Posted a s 448 d i start critical)
    (data : Sample a.b (original a) d.pos x) :
    ∃ t, Runs a (firstHostLog a.b d) s t ∧ bytes a t = bytes a s ∧
      Posted a t (if x ≠ 43 then 490 else 464) d i start critical ∧
      HasWord t 5 (inputAt a.b d.pos) := by
  have h := c.ready.active
  have cmp : (x.toBitVec.setWidth 64 ≠ 43#64) ↔ x ≠ 43 := by
    exact (show ∀ v : BitVec 8, (v.setWidth 64 ≠ 43#64) ↔ UInt8.ofBitVec v ≠ 43 by decide +kernel) _
  have p160 : At (a := a) load s 448 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs160 : HasWord s 9 (a.b.base) := c.ready.base
  have rhs160 : HasWord s 23 (BitVec.ofNat 64 d.pos) := c.first
  obtain ⟨r160,p161⟩ := one_add e p160 (by decide) (lhs := 9) (rhs := 23) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs160 rhs160 rfl
  let u161 := regStep load.actualEntry 448 s 5 (inputAt a.b d.pos)
  change At (a := a) load u161 452 at p161
  have ptr : HasWord u161 5 (inputAt a.b d.pos) := word_set (validReg _ (by decide)) _
  have see : reg u161 .x5 = inputAt a.b d.pos := by
    change u161.regs.get? .x5 = some (inputAt a.b d.pos) at ptr
    simp [reg,ptr]
  have grant : canRead a.b (inputAt a.b d.pos) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead data.fits))⟩
  obtain ⟨r161,p162⟩ := one_load1 e p161 (by decide) (src := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 0 rfl (inputAt a.b d.pos)
    (BitVec.add_zero _) grant (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val := sourceByte (s := u161) e data h.bank
  rw [val] at r161 p162
  let u162 := regStep load.actualEntry 452 u161 6 (x.toBitVec.setWidth 64)
  change At (a := a) load u162 456 at p162
  obtain ⟨r162,p163⟩ := one_addi e p162 (by decide) (src := 0) (dst := 7) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 43 rfl
  let u163 := regStep load.actualEntry 456 u162 7 43
  change At (a := a) load u163 460 at p163
  have lhs : HasWord u163 6 (x.toBitVec.setWidth 64) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs : HasWord u163 7 (43#64) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e p163 (by decide) (lhs := 6) (rhs := 7) (target := 490)
    .ne (30) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    lhs rhs rfl (pc_relative _ _ rfl) (by decide)
  have flagEq : decide (x.toBitVec.setWidth 64 ≠ 43#64) = decide (x ≠ 43) := by
    exact decide_eq_decide.mpr cmp
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  have save : Kept s u163 := by
    constructor <;> intro v hv <;> exact (((hv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have path := r160.append (r161.append (r162.append (q)))
  simp only [observe,e.width,see,List.cons_append,List.nil_append] at path
  have full : Runs a (firstHostLog a.b d) s (if x ≠ 43 then
      jumpStep load.actualEntry 460 u163 (address load.actualEntry 490) else skipStep load.actualEntry 460 u163) := by
    unfold firstHostLog;rw [e.link.current];exact path
  by_cases take : x ≠ 43
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u163 (jumpStep load.actualEntry 460 u163 (address load.actualEntry 490)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 490) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_,?_⟩
    · exact jump_keeps ((((c.lo).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((c.hi).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((ptr).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u163 (skipStep load.actualEntry 460 u163) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 464) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_,?_⟩
    · exact skip_keeps ((((c.lo).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((c.hi).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((ptr).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)

def secondHostLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 464,4,[(.read,inputAt b (d.pos+1),1)]⟩,
   ⟨b.entry + 468,4,[]⟩,
   ⟨b.entry + 470,4,[]⟩]

theorem secondHostScope (e : Loaded load a) {d : Target} (fit : (d.pos+1) < a.b.extent) :
    Scoped .linuxRV a.b (secondHostLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 464) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b (d.pos+1),1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 470) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem secondHost (e : Loaded load a) {x : UInt8} (c : Posted a s 464 d i start critical)
    (data : Sample a.b (original a) (d.pos+1) x) (ptr : HasWord s 5 (inputAt a.b d.pos)) :
    ∃ t, Runs a (secondHostLog a.b d) s t ∧ bytes a t = bytes a s ∧
      Posted a t (if x ≠ 6 then 490 else 474) d i start critical := by
  have h := c.ready.active
  have cmp : (x.toBitVec.setWidth 64 ≠ 6#64) ↔ x ≠ 6 := by
    exact (show ∀ v : BitVec 8, (v.setWidth 64 ≠ 6#64) ↔ UInt8.ofBitVec v ≠ 6 by decide +kernel) _
  have p164 : At (a := a) load s 464 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have see : reg s .x5 = inputAt a.b d.pos := by
    change s.regs.get? .x5 = some (inputAt a.b d.pos) at ptr
    simp [reg,ptr]
  have grant : canRead a.b (inputAt a.b (d.pos+1)) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead data.fits))⟩
  obtain ⟨r164,p165⟩ := one_load1 e p164 (by decide) (src := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 1 rfl (inputAt a.b (d.pos+1))
    (byteOffset _ _ 1) grant (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val := sourceByte (s := s) e data h.bank
  rw [val] at r164 p165
  let u165 := regStep load.actualEntry 464 s 6 (x.toBitVec.setWidth 64)
  change At (a := a) load u165 468 at p165
  obtain ⟨r165,p166⟩ := one_addi e p165 (by decide) (src := 0) (dst := 7) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 6 rfl
  let u166 := regStep load.actualEntry 468 u165 7 6
  change At (a := a) load u166 470 at p166
  have lhs : HasWord u166 6 (x.toBitVec.setWidth 64) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs : HasWord u166 7 (6#64) := word_set (validReg _ (by decide)) _
  have off : inputAt a.b d.pos + 1 = inputAt a.b (d.pos+1) := byteOffset _ _ 1
  obtain ⟨q,f⟩ := one_branch e p166 (by decide) (lhs := 6) (rhs := 7) (target := 490)
    .ne (20) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    lhs rhs rfl (pc_relative _ _ rfl) (by decide)
  have flagEq : decide (x.toBitVec.setWidth 64 ≠ 6#64) = decide (x ≠ 6) := by
    exact decide_eq_decide.mpr cmp
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flagEq,decide_eq_true_eq] at q f
  have save : Kept s u166 := by
    constructor <;> intro v hv <;> exact ((hv).regKeep (by decide)).regKeep (by decide)
  have path := r164.append (r165.append (q))
  simp only [observe,e.width,see,off,List.cons_append,List.nil_append] at path
  have full : Runs a (secondHostLog a.b d) s (if x ≠ 6 then
      jumpStep load.actualEntry 470 u166 (address load.actualEntry 490) else skipStep load.actualEntry 470 u166) := by
    unfold secondHostLog;rw [e.link.current];exact path
  by_cases take : x ≠ 6
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u166 (jumpStep load.actualEntry 470 u166 (address load.actualEntry 490)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 490) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact jump_keeps (((c.lo).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (((c.hi).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u166 (skipStep load.actualEntry 470 u166) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 474) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept live ?_ ?_⟩
    · exact skip_keeps (((c.lo).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (((c.hi).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)

end Quic.CertExts.RISCV64
