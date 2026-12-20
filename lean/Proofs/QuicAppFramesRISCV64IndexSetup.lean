import Proofs.QuicAppFramesRISCV64IndexSites
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 500000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


variable {x : Slot} {m : Bytes} {n : Nat}

def indexSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 646,fetchWidth (address b.entry 646) 646,[]⟩,
   ⟨address b.entry 648,fetchWidth (address b.entry 648) 648,[(.write,cell .linuxRV b 176,8)]⟩,
   ⟨address b.entry 650,fetchWidth (address b.entry 650) 650,[]⟩,
   ⟨address b.entry 654,fetchWidth (address b.entry 654) 654,[]⟩,
   ⟨address b.entry 656,fetchWidth (address b.entry 656) 656,[]⟩]

theorem setupLookup (e : Loaded l a) (x : Slot) (h : Active l a s 646 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (value : HasWord s 22 (BitVec.ofNat 64 x.index.toNat)) :
    ∃ t, Path engine .linuxRV a.b (indexSetupLog a.b) s t ∧
      BeforeLookup l a m n x t ∧ Scoped .linuxRV a.b (indexSetupLog a.b) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 176) (by decide)
  have p0 : At (a := a) l s 646 := h.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 22) (dst := 10) (by decide +kernel)
    (inst646 s (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl value rfl
  rw [show (0 : Address) + BitVec.ofNat 64 x.index.toNat = _ from BitVec.zero_add _] at mv0 p1
  let u1 := regStep l.actualEntry 646 s 10 (BitVec.ofNat 64 x.index.toNat)
  change At (a := a) l u1 648 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 646,fetchWidth (address l.actualEntry 646) 646,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 10 (BitVec.ofNat 64 x.index.toNat) := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 176) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 10) (by decide +kernel)
    (inst648 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 176) sp flag 176 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 648 u1 (a.physical (cell .linuxRV a.b 176)) 8 ((BitVec.ofNat 64 x.index.toNat : Address).setWidth (8*8))
  change At (a := a) l u2 650 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 648,fetchWidth (address l.actualEntry 648) 648,
    [(.write,reg u1 .x2+176,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 648) (w := BitVec.ofNat 64 x.index.toNat) (s := u1) e slot
  have pushed := bank.push (i := 176) (w := BitVec.ofNat 64 x.index.toNat) g (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have h2 : Active l a u2 650 n :=
    ⟨p2,(h.sp.regKeep (by decide)).storeKeep,
      (h.arena.regKeep (by decide)).storeKeep,
      (h.packet.regKeep (by decide)).storeKeep,
      (h.connection.regKeep (by decide)).storeKeep,
      (h.cursor.regKeep (by decide)).storeKeep,
      (h.limit.regKeep (by decide)).storeKeep,
      (h.report.regKeep (by decide)).storeKeep,
      (h.space.regKeep (by decide)).storeKeep,
      (h.start.regKeep (by decide)).storeKeep⟩
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 25) (dst := 10) (by decide +kernel)
    (inst650 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.arena 928 rfl
  let u3 := regStep l.actualEntry 650 u2 10 (tablePtr a.b)
  change At (a := a) l u3 654 at p3
  have h3 : Active l a u3 654 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 650,fetchWidth (address l.actualEntry 650) 650,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (tablePtr a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst654 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 176 rfl
  let u4 := regStep l.actualEntry 654 u3 11 (indexInput .linuxRV a.b)
  change At (a := a) l u4 656 at p4
  have h4 : Active l a u4 656 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 654,fetchWidth (address l.actualEntry 654) 654,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (indexInput .linuxRV a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst656 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 184 rfl
  let u5 := regStep l.actualEntry 656 u4 12 (indexOutput .linuxRV a.b)
  change At (a := a) l u5 658 at p5
  have h5 : Active l a u5 658 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 656,fetchWidth (address l.actualEntry 656) 656,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 12 (indexOutput .linuxRV a.b) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨h5,pushed,?_,?_,arg4⟩,?_⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  · exact arg3.regKeep (by decide)
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 646)
    (by change 646 + _ ≤ 774;have := (fw 646).2;omega) (fw 646).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by change 648 + _ ≤ 774;have := (fw 648).2;omega) (fw 648).1 (singleAccess (x := (.write,cell .linuxRV a.b 176,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 650)
    (by change 650 + _ ≤ 774;have := (fw 650).2;omega) (fw 650).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 654)
    (by change 654 + _ ≤ 774;have := (fw 654).2;omega) (fw 654).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 656)
    (by change 656 + _ ≤ 774;have := (fw 656).2;omega) (fw 656).1 noAccess) ?_
  exact .empty

end Quic.AppFrames.RISCV64
