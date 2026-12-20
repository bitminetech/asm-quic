import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64LossCount

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

def selectLossLog (b : Buffers) : List Event :=
  [⟨address b.entry 666,fetchWidth (address b.entry 666) 666,[(.read,b.stream+136,8)]⟩,
   ⟨address b.entry 670,fetchWidth (address b.entry 670) 670,[(.read,b.stream+144,8)]⟩,
   ⟨address b.entry 674,fetchWidth (address b.entry 674) 674,[]⟩,
   ⟨address b.entry 678,fetchWidth (address b.entry 678) 678,[]⟩,
   ⟨address b.entry 680,fetchWidth (address b.entry 680) 680,[]⟩,
   ⟨address b.entry 682,fetchWidth (address b.entry 682) 682,[]⟩,
   ⟨address b.entry 684,fetchWidth (address b.entry 684) 684,[]⟩]

theorem selectLossScope (e : Loaded l a) : Scoped .linuxRV a.b (selectLossLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 666)
    (by change 666 + _ ≤ 1040;have := (fw 666).2;omega) (fw 666).1 (singleAccess
      (x := (.read,a.b.stream+136,8)) (show reads .linuxRV a.b (a.b.stream+136) 8 from
        .inl (g.streamRead (i := 136) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 670)
    (by change 670 + _ ≤ 1040;have := (fw 670).2;omega) (fw 670).1 (singleAccess
      (x := (.read,a.b.stream+144,8)) (show reads .linuxRV a.b (a.b.stream+144) 8 from
        .inl (g.streamRead (i := 144) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 674)
    (by change 674 + _ ≤ 1040;have := (fw 674).2;omega) (fw 674).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 678)
    (by change 678 + _ ≤ 1040;have := (fw 678).2;omega) (fw 678).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 680)
    (by change 680 + _ ≤ 1040;have := (fw 680).2;omega) (fw 680).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 682)
    (by change 682 + _ ≤ 1040;have := (fw 682).2;omega) (fw 682).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 684)
    (by change 684 + _ ≤ 1040;have := (fw 684).2;omega) (fw 684).1 noAccess) ?_
  exact .empty


theorem selectLoss (e : Loaded l a) (src : DataAt l a s 666 q)
    (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0) :
    ∃ t m, Path engine .linuxRV a.b (selectLossLog a.b) s t ∧
      Selected l a m q (lossJob q) .lost t ∧
      DataView .linuxRV a.b (bytes a a.initial) m q := by
  obtain ⟨first,last⟩ := LossImage.head (q := q) (src.words e).losses
  have lt := (valid.head pending).1
  obtain ⟨h,m,bank,data⟩ := src
  have p0 := h.atSite
  let x := mappedBytes (mapping a s) (a.b.stream+136) 8
  let y := mappedBytes (mapping a s) (a.b.stream+144) 8
  have h0 := h
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 6) (by decide +kernel)
    (inst666 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h0.stream 136 rfl (a.b.stream+136) rfl
    ⟨by decide,e.geometry.streamAligned (i := 136) (by decide) (by decide),
      .inl (e.geometry.streamRead (i := 136) (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u1 := regStep l.actualEntry 666 s 6 x
  change At (a := a) l u1 670 at p1
  have h1 := h0.regNext p1 (by decide)
  have ev0 := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 666,fetchWidth (address l.actualEntry 666) 666,
    [(.read,reg s .x18+136,8)]⟩] s u1 at ev0
  have loc0 : reg s .x18 = a.b.stream := by
    have get : s.regs.get? .x18 = some a.b.stream := h0.stream
    simp [reg,get]
  rw [loc0] at ev0
  have arg1 : HasWord u1 6 x := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 18) (dst := 7) (by decide +kernel)
    (inst670 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1.stream 144 rfl (a.b.stream+144) rfl
    ⟨by decide,e.geometry.streamAligned (i := 144) (by decide) (by decide),
      .inl (e.geometry.streamRead (i := 144) (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let u2 := regStep l.actualEntry 670 u1 7 y
  change At (a := a) l u2 674 at p2
  have h2 := h1.regNext p2 (by decide)
  have ev1 := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 670,fetchWidth (address l.actualEntry 670) 670,
    [(.read,reg u1 .x18+144,8)]⟩] u1 u2 at ev1
  have loc1 : reg u1 .x18 = a.b.stream := by
    have get : u1.regs.get? .x18 = some a.b.stream := h1.stream
    simp [reg,get]
  rw [loc1] at ev1
  have arg2 : HasWord u2 6 x := arg1.regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_sub e p2 (lhs := 7) (rhs := 6) (dst := 12) (by decide +kernel)
    (inst674 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) y x
    (word_set (validReg _ (by decide)) _) arg2 rfl
  let u3 := regStep l.actualEntry 674 u2 12 (y-x)
  change At (a := a) l u3 678 at p3
  have h3 := h2.regNext p3 (by decide)
  obtain ⟨r3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 6) (dst := 10) (by decide +kernel)
    (inst678 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 x rfl (arg2.regKeep (by decide)) rfl
  rw [show (0 : Address)+x = x by simp] at r3 p4
  let u4 := regStep l.actualEntry 678 u3 10 x
  change At (a := a) l u4 680 at p4
  have h4 := h3.regNext p4 (by decide)
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 0) (dst := 11) (by decide +kernel)
    (inst680 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u5 := regStep l.actualEntry 680 u4 11 0
  change At (a := a) l u5 682 at p5
  have h5 := h4.regNext p5 (by decide)
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 0) (dst := 22) (by decide +kernel)
    (inst682 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u6 := regStep l.actualEntry 682 u5 22 0
  change At (a := a) l u6 684 at p6
  have h6 := h5.tagNext p6
  obtain ⟨r6,p7⟩ := one_jal e p6 (dest := 878) (by decide +kernel)
    (inst684 u6 (e.controls _ p6.frame).2.1) 194 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have start : x = BitVec.ofNat 64 (lossJob q).offset := wordFromNat first
  have count : y-x = BitVec.ofNat 64 (lossJob q).count :=
    wordFromNat (wordSub last first (Nat.le_of_lt lt))
  rw [selectLossLog,e.located.entry]
  refine ⟨_,m,ev0.append (ev1.append (r2.path.append (r3.path.append
    (r4.path.append (r5.path.append r6.path))))),⟨h6.jumpNext p7,bank,?_,?_,?_,?_⟩,data⟩
  · rw [← start]
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  · apply jump_keeps _ (by decide) (by decide)
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  · rw [← count]
    apply jump_keeps _ (by decide) (by decide)
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  · apply jump_keeps _ (by decide) (by decide)
    exact word_set (validReg _ (by decide)) _

end Quic.StreamOut.RISCV64
