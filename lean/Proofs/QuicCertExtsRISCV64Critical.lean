import Proofs.QuicCertExtsRISCV64SetFlag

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



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

def checkSizeLog (b : Buffers) : List Event :=
  [⟨b.entry + 340,4,[]⟩,
   ⟨b.entry + 344,4,[]⟩]

theorem checkSizeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (checkSizeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkSize (e : Loaded load a) {n : Nat}
    (c : Pending a s 340 d i false) (vals : Values s tag first (first+n))
    (small : n ≤ 2048) (one : HasWord s 5 1) :
    ∃ t, Runs a (checkSizeLog a.b) s t ∧ bytes a t = bytes a s ∧
      Pending a t (if n ≠ 1 then 562 else 348) d i false ∧ Values t tag first (first+n) := by
  have b := c.ready
  have h := b.active
  have compare : (BitVec.ofNat 64 n ≠ 1#64) ↔ n ≠ 1 :=
    not_congr (natWord (j := 1) (by omega) (by decide))
  have p124 : At (a := a) load s 340 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs124 : HasWord s 15 (BitVec.ofNat 64 (first+n)) := vals.lastWord
  have rhs124 : HasWord s 14 (BitVec.ofNat 64 first) := vals.firstWord
  obtain ⟨r124,p125⟩ := one_sub e p124 (by decide) (lhs := 15) (rhs := 14) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs124 rhs124 rfl
  rw [spanSubtract] at r124 p125
  let u125 := regStep load.actualEntry 340 s 6 (BitVec.ofNat 64 n)
  change At (a := a) load u125 344 at p125
  have word6 : HasWord u125 6 (BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have word5 : HasWord u125 5 (1#64) := one.regKeep (by decide)
  obtain ⟨q,f⟩ := one_branch e p125 (by decide) (lhs := 6) (rhs := 5) (target := 562)
    .ne 218 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    word6 word5 rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide (BitVec.ofNat 64 n ≠ 1#64) = decide (n ≠ 1) :=
    decide_eq_decide.mpr compare
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have save : Kept s u125 := by
    constructor <;> intro v hv <;> exact (hv).regKeep (by decide)
  have path := r124.append (q)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (checkSizeLog a.b) s (if n ≠ 1 then
      jumpStep load.actualEntry 344 u125 (address load.actualEntry 562) else skipStep load.actualEntry 344 u125) := by
    unfold checkSizeLog;rw [e.link.current];exact path
  by_cases take : n ≠ 1
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u125 (jumpStep load.actualEntry 344 u125 (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 562) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept (kept.ready b live),?_,?_,?_⟩
    · exact jump_keeps ((vals.tagWord).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((vals.firstWord).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((vals.lastWord).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u125 (skipStep load.actualEntry 344 u125) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 348) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept (kept.ready b live),?_,?_,?_⟩
    · exact skip_keeps ((vals.tagWord).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((vals.firstWord).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((vals.lastWord).regKeep (by decide)) (by decide) (by decide)

def checkFFLog (b : Buffers) (first : Nat) : List Event :=
  [⟨b.entry + 348,4,[]⟩,
   ⟨b.entry + 352,4,[(.read,inputAt b first,1)]⟩,
   ⟨b.entry + 356,4,[]⟩,
   ⟨b.entry + 360,4,[]⟩]

theorem checkFFScope (e : Loaded load a) {first : Nat} (fit : first < a.b.extent) :
    Scoped .linuxRV a.b (checkFFLog a.b first) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 348) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b first,1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 356) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkFF (e : Loaded load a) {v : UInt8}
    (c : Pending a s 348 d i false) (vals : Values s tag first last)
    (sample : Sample a.b (original a) first v) :
    ∃ t, Runs a (checkFFLog a.b first) s t ∧ bytes a t = bytes a s ∧
      Pending a t (if v ≠ 255 then 562 else 364) d i false ∧ Values t tag first last := by
  have b := c.ready
  have h := b.active
  have compare : (v.toBitVec.setWidth 64 ≠ 255#64) ↔ v ≠ 255 := by
    exact (show ∀ x : BitVec 8, (x.setWidth 64 ≠ 255#64) ↔ UInt8.ofBitVec x ≠ 255 by decide +kernel) _
  have p126 : At (a := a) load s 348 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs126 : HasWord s 9 (a.b.base) := b.base
  have rhs126 : HasWord s 14 (BitVec.ofNat 64 first) := vals.firstWord
  obtain ⟨r126,p127⟩ := one_add e p126 (by decide) (lhs := 9) (rhs := 14) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs126 rhs126 rfl
  let u127 := regStep load.actualEntry 348 s 6 (inputAt a.b first)
  change At (a := a) load u127 352 at p127
  have ptr : HasWord u127 6 (inputAt a.b first) := word_set (validReg _ (by decide)) _
  have see : reg u127 .x6 = inputAt a.b first := by
    change u127.regs.get? .x6 = some (inputAt a.b first) at ptr
    simp [reg,ptr]
  have grant : canRead a.b (inputAt a.b first) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead sample.fits))⟩
  obtain ⟨r127,p128⟩ := one_load1 e p127 (by decide) (src := 6) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 0 rfl _
    (BitVec.add_zero _) grant (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val : mappedBytes (mapping a u127) (inputAt a.b first) 1 = v.toBitVec :=
    sourceByte (s := u127) e sample h.bank
  rw [val] at r127 p128
  let u128 := regStep load.actualEntry 352 u127 6 (v.toBitVec.setWidth 64)
  change At (a := a) load u128 356 at p128
  obtain ⟨r128,p129⟩ := one_addi e p128 (by decide) (src := 0) (dst := 5) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 255 rfl
  let u129 := regStep load.actualEntry 356 u128 5 255
  change At (a := a) load u129 360 at p129
  have word6 : HasWord u129 6 (v.toBitVec.setWidth 64) :=
    (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have word5 : HasWord u129 5 (255#64) := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e p129 (by decide) (lhs := 6) (rhs := 5) (target := 562)
    .ne 202 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    word6 word5 rfl (pc_relative _ _ rfl) (by decide)
  have flag : decide (v.toBitVec.setWidth 64 ≠ 255#64) = decide (v ≠ 255) :=
    decide_eq_decide.mpr compare
  simp only [Quic.HeapFree.RISCV64.Condition.holds,flag,decide_eq_true_eq] at q f
  have save : Kept s u129 := by
    constructor <;> intro v hv <;> exact (((hv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have path := r126.append (r127.append (r128.append (q)))
  simp only [observe,e.width,see,List.cons_append,List.nil_append] at path
  have full : Runs a (checkFFLog a.b first) s (if v ≠ 255 then
      jumpStep load.actualEntry 360 u129 (address load.actualEntry 562) else skipStep load.actualEntry 360 u129) := by
    unfold checkFFLog;rw [e.link.current];exact path
  by_cases take : v ≠ 255
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    have preserved : Kept u129 (jumpStep load.actualEntry 360 u129 (address load.actualEntry 562)) := .jump
    have kept := save.chain preserved
    have live := kept.live (pc := 562) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept (kept.ready b live),?_,?_,?_⟩
    · exact jump_keeps ((((vals.tagWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((vals.firstWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((vals.lastWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    have preserved : Kept u129 (skipStep load.actualEntry 360 u129) := .skip
    have kept := save.chain preserved
    have live := kept.live (pc := 364) h (by rw [e.link.current];exact f.pc)
      (h.frame.mem f.frame rfl) h.bank
    refine ⟨_,full,rfl,c.keep kept (kept.ready b live),?_,?_,?_⟩
    · exact skip_keeps ((((vals.tagWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((vals.firstWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((vals.lastWord).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)

end Quic.CertExts.RISCV64
