import Proofs.QuicCertExtsRISCV64Compare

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



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def pairBytesLog (b : Buffers) (d : Target) (old k : Nat) : List Event :=
  [⟨b.entry + 274,4,[]⟩,
   ⟨b.entry + 278,4,[]⟩,
   ⟨b.entry + 282,4,[(.read,inputAt b (old+k),1)]⟩,
   ⟨b.entry + 286,4,[(.read,inputAt b (d.pos+k),1)]⟩]

theorem pairBytesScope (e : Loaded load a) {d : Target} {old k : Nat} (lft : old+k < a.b.extent) (rgt : d.pos+k < a.b.extent) :
    Scoped .linuxRV a.b (pairBytesLog a.b d old k) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 274) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 278) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 282) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b (old+k),1) from .inr (.inl (g.windowRead lft))))) ?_
  refine Scoped.cons (g.observed (d := 286) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,inputAt a.b (d.pos+k),1) from .inr (.inl (g.windowRead rgt))))) ?_
  exact Scoped.empty

theorem pairBytes (e : Loaded load a) (c : Comparing a s 274 d j old k)
    (lft : Sample a.b (original a) (old+k) x) (rgt : Sample a.b (original a) (d.pos+k) y) :
    ∃ t, Runs a (pairBytesLog a.b d old k) s t ∧ bytes a t = bytes a s ∧
      Compared a t 290 d j old k x y := by
  have look := c.search.lookup
  have key := look.key
  have h := key.measured.ready.active
  have plus (i : Nat) : inputAt a.b i + BitVec.ofNat 64 k = inputAt a.b (i+k) := by
    unfold inputAt;rw [BitVec.ofNat_add,BitVec.add_assoc]
  have p100 : At (a := a) load s 274 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs100 : HasWord s 6 (inputAt a.b old) := c.left
  have rhs100 : HasWord s 28 (BitVec.ofNat 64 k) := c.index
  obtain ⟨r100,p101⟩ := one_add e p100 (by decide) (lhs := 6) (rhs := 28) (dst := 29)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs100 rhs100 rfl
  rw [plus] at r100 p101
  let u101 := regStep load.actualEntry 274 s 29 (inputAt a.b (old+k))
  change At (a := a) load u101 278 at p101
  have lhs101 : HasWord u101 7 (inputAt a.b d.pos) := (c.right).regKeep (by decide)
  have rhs101 : HasWord u101 28 (BitVec.ofNat 64 k) := (c.index).regKeep (by decide)
  obtain ⟨r101,p102⟩ := one_add e p101 (by decide) (lhs := 7) (rhs := 28) (dst := 30)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs101 rhs101 rfl
  rw [plus] at r101 p102
  let u102 := regStep load.actualEntry 278 u101 30 (inputAt a.b (d.pos+k))
  change At (a := a) load u102 282 at p102
  have ptr102 : HasWord u102 29 (inputAt a.b (old+k)) := (word_set (n := 29) (validReg _ (by decide)) _).regKeep (by decide)
  have see102 : reg u102 .x29 = inputAt a.b (old+k) := by
    change u102.regs.get? .x29 = some (inputAt a.b (old+k)) at ptr102
    simp [reg,ptr102]
  have grant102 : canRead a.b (inputAt a.b (old+k)) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead lft.fits))⟩
  obtain ⟨r102,p103⟩ := one_load1 e p102 (by decide) (src := 29) (dst := 29)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr102 0 rfl _
    (BitVec.add_zero _) grant102 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val102 : mappedBytes (mapping a u102) (inputAt a.b (old+k)) 1 = x.toBitVec :=
    sourceByte (s := u102) e lft h.bank
  rw [val102] at r102 p103
  let u103 := regStep load.actualEntry 282 u102 29 (x.toBitVec.setWidth 64)
  change At (a := a) load u103 286 at p103
  have ptr103 : HasWord u103 30 (inputAt a.b (d.pos+k)) := (word_set (n := 30) (validReg _ (by decide)) _).regKeep (by decide)
  have see103 : reg u103 .x30 = inputAt a.b (d.pos+k) := by
    change u103.regs.get? .x30 = some (inputAt a.b (d.pos+k)) at ptr103
    simp [reg,ptr103]
  have grant103 : canRead a.b (inputAt a.b (d.pos+k)) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl (e.geometry.windowRead rgt.fits))⟩
  obtain ⟨r103,p104⟩ := one_load1 e p103 (by decide) (src := 30) (dst := 30)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr103 0 rfl _
    (BitVec.add_zero _) grant103 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val103 : mappedBytes (mapping a u103) (inputAt a.b (d.pos+k)) 1 = y.toBitVec :=
    sourceByte (s := u103) e rgt h.bank
  rw [val103] at r103 p104
  let u104 := regStep load.actualEntry 286 u103 30 (y.toBitVec.setWidth 64)
  change At (a := a) load u104 290 at p104
  have path := r100.append (r101.append (r102.append (r103)))
  simp only [observe,e.width,see102,see103,List.cons_append,List.nil_append] at path
  have saved : Kept s u104 := by
    constructor <;> intro v hv <;> exact ((((hv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have live := saved.live (pc := 290) h (by rw [e.link.current];exact p104.pc)
    (h.frame.mem p104.frame rfl) h.bank
  have held := look.keep saved live
  refine ⟨u104,?_,rfl,⟨⟨held,?_⟩,?_,?_,?_⟩,?_,?_⟩
  · unfold pairBytesLog;rw [e.link.current];exact path
  · exact ((((c.search.index).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.left).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.right).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.index).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 29) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (n := 30) (validReg _ (by decide)) _

end Quic.CertExts.RISCV64
