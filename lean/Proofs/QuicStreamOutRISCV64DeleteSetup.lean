import Proofs.QuicStreamOutRISCV64DeleteSites


noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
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

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

def deleteSlots (a : Invocation) := (120,(4 : Address))::(112,0)::dataSlots a

structure BeforeDelete (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset .remove) n
  bank : Installed .linuxRV a.b m (bytes a s) (deleteSlots a)
  list : HasWord s 10 (listBase a.b)
  arg : HasWord s 11 (cell .linuxRV a.b 112)

def deleteSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 708,fetchWidth (address b.entry 708) 708,[]⟩,
   ⟨address b.entry 712,fetchWidth (address b.entry 712) 712,[]⟩,
   ⟨address b.entry 714,fetchWidth (address b.entry 714) 714,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 716,fetchWidth (address b.entry 716) 716,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 718,fetchWidth (address b.entry 718) 718,[]⟩]

theorem setupDelete (e : Loaded l a) (h : Active l a s 708 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (deleteSetupLog a.b) s t ∧
      BeforeDelete l a m n t ∧ Scoped .linuxRV a.b (deleteSetupLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 112) (by decide)
  have hi := g.cellWrite (i := 120) (by decide)
  have p0 : At (a := a) l s 708 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 18) (dst := 10) (by decide +kernel)
    (inst708 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.stream 128 rfl
  let u1 := regStep l.actualEntry 708 s 10 (listBase a.b)
  change At (a := a) l u1 712 at p1
  have h1 : Active l a u1 712 n := h.regNext p1 (by decide)
  have ptr : HasWord u1 10 (listBase a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
    (inst712 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 4 rfl
  let u2 := regStep l.actualEntry 712 u1 11 4
  change At (a := a) l u2 714 at p2
  have h2 : Active l a u2 714 n := h1.regNext p2 (by decide)
  have cap : HasWord u2 11 4 := word_set (validReg _ (by decide)) _
  have slot2 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 0) (by decide +kernel)
    (inst714 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (cell .linuxRV a.b 112) h2.sp rfl 112 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 714 u2 (a.physical (cell .linuxRV a.b 112)) 8
    ((0 : Address).setWidth (8*8))
  change At (a := a) l u3 716 at p3
  have h3 : Active l a u3 716 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 714,fetchWidth (address l.actualEntry 714) 714,
    [(.write,reg u2 .x2+112,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 714) (w := 0) (s := u2) e slot2
  have bank3 := bank.push (i := 112) g (by decide) (by decide) (by simp [dataSlots,controlSlots,saved]) mem2
  have slot3 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 11) (by decide +kernel)
    (inst716 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 120) h3.sp cap.storeKeep 120 rfl rfl slot3.1 slot3.1.2.1
  let u4 := storeStep l.actualEntry 716 u3 (a.physical (cell .linuxRV a.b 120)) 8
    ((4 : Address).setWidth (8*8))
  change At (a := a) l u4 718 at p4
  have h4 : Active l a u4 718 n := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 716,fetchWidth (address l.actualEntry 716) 716,
    [(.write,reg u3 .x2+120,8)]⟩] u3 u4 at r3
  rw [reg2 h3.sp] at r3
  have mem3 := slot_store (off := 716) (w := 4) (s := u3) e slot3
  have bank4 := bank3.push (i := 120) g (by decide) (by decide) (by simp [dataSlots,controlSlots,saved]) mem3
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst718 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 112 rfl
  let u5 := regStep l.actualEntry 718 u4 11 (cell .linuxRV a.b 112)
  change At (a := a) l u5 720 at p5
  have h5 : Active l a u5 720 n := h4.regNext p5 (by decide)
  have arg : HasWord u5 11 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  refine ⟨u5,?_,⟨h5,bank4,?_,arg⟩,?_⟩
  · rw [deleteSetupLog,e.located.entry]
    exact r0.path.append (r1.path.append (r2.append (r3.append r4.path)))
  · apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    exact ptr.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 708)
    (by change 708 + _ ≤ 1040;have := (fw 708).2;omega) (fw 708).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 712)
    (by change 712 + _ ≤ 1040;have := (fw 712).2;omega) (fw 712).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 714)
    (by change 714 + _ ≤ 1040;have := (fw 714).2;omega) (fw 714).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 716)
    (by change 716 + _ ≤ 1040;have := (fw 716).2;omega) (fw 716).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 718)
    (by change 718 + _ ≤ 1040;have := (fw 718).2;omega) (fw 718).1 noAccess) ?_
  exact .empty

end Quic.StreamOut.RISCV64
