import Proofs.QuicFramesOutRISCV64SpaceSites
import Proofs.QuicFramesOutRISCV64CloseEnd
import Proofs.QuicFramesOutRISCV64Invoke

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

def space2SetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 390,fetchWidth (address b.entry 390) 390,[]⟩,
   ⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[(.write,cell p b 208,8)]⟩,
   ⟨address b.entry 394,fetchWidth (address b.entry 394) 394,[]⟩,
   ⟨address b.entry 396,fetchWidth (address b.entry 396) 396,[]⟩]

theorem space2SetupScope (e : Loaded l a) : Scoped .linuxRV a.b (space2SetupLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 390)
    (by change 390 + _ ≤ 1012;have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 1012;have := (fw 392).2;omega) (fw 392).1 (singleAccess (x := (.write,cell .linuxRV a.b 208,8)) (g.cellWrite (i := 208) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by change 394 + _ ≤ 1012;have := (fw 394).2;omega) (fw 394).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by change 396 + _ ≤ 1012;have := (fw 396).2;omega) (fw 396).1 noAccess) ?_
  exact .empty

theorem space2Setup (e : Loaded l a) (h : Active l a s 390 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (space2SetupLog .linuxRV a.b) s t ∧
      Active l a t 398 n ∧
      Installed .linuxRV a.b m (bytes a t) ((208,2)::dataSlots a) ∧
      HasWord t 10 (cell .linuxRV a.b 208) ∧
      HasWord t 11 (cell .linuxRV a.b 216) := by
  have g := e.geometry
  have p0 : At (a := a) l s 390 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (inst390 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u1 := regStep l.actualEntry 390 s 11 2
  change At (a := a) l u1 392 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 390,fetchWidth (address l.actualEntry 390) 390,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 11 2 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 208) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 11) (by decide +kernel)
    (inst392 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 208) sp flag 208 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 392 u1 (a.physical (cell .linuxRV a.b 208)) 8 ((2 : Address).setWidth (8*8))
  change At (a := a) l u2 394 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 392,fetchWidth (address l.actualEntry 392) 392,
    [(.write,reg u1 .x2+208,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 392) (w := 2) (s := u1) e slot
  have pushed := bank.push (i := 208) (w := 2) g (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have h1 : Active l a u1 392 n := h.regNext p1 (by decide)
  have h2 : Active l a u2 394 n := h1.storeNext p2
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst394 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 208 rfl
  let u3 := regStep l.actualEntry 394 u2 10 (cell .linuxRV a.b 208)
  change At (a := a) l u3 396 at p3
  have h3 : Active l a u3 396 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 394,fetchWidth (address l.actualEntry 394) 394,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (cell .linuxRV a.b 208) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst396 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 216 rfl
  let u4 := regStep l.actualEntry 396 u3 11 (cell .linuxRV a.b 216)
  change At (a := a) l u4 398 at p4
  have h4 : Active l a u4 398 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 396,fetchWidth (address l.actualEntry 396) 396,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (cell .linuxRV a.b 216) := word_set (validReg _ (by decide)) _
  exact ⟨u4,r0.append (r1.append (r2.append r3)),h4,pushed,arg0.regKeep (by decide),arg1⟩

def space1SetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 424,fetchWidth (address b.entry 424) 424,[]⟩,
   ⟨address b.entry 426,fetchWidth (address b.entry 426) 426,[(.write,cell p b 208,8)]⟩,
   ⟨address b.entry 428,fetchWidth (address b.entry 428) 428,[]⟩,
   ⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[]⟩]

theorem space1SetupScope (e : Loaded l a) : Scoped .linuxRV a.b (space1SetupLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 424)
    (by change 424 + _ ≤ 1012;have := (fw 424).2;omega) (fw 424).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 426)
    (by change 426 + _ ≤ 1012;have := (fw 426).2;omega) (fw 426).1 (singleAccess (x := (.write,cell .linuxRV a.b 208,8)) (g.cellWrite (i := 208) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by change 428 + _ ≤ 1012;have := (fw 428).2;omega) (fw 428).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 430)
    (by change 430 + _ ≤ 1012;have := (fw 430).2;omega) (fw 430).1 noAccess) ?_
  exact .empty

theorem space1Setup (e : Loaded l a) (h : Active l a s 424 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (space1SetupLog .linuxRV a.b) s t ∧
      Active l a t 432 n ∧
      Installed .linuxRV a.b m (bytes a t) ((208,1)::dataSlots a) ∧
      HasWord t 10 (cell .linuxRV a.b 208) ∧
      HasWord t 11 (cell .linuxRV a.b 216) := by
  have g := e.geometry
  have p0 : At (a := a) l s 424 := h.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (inst424 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 424 s 11 1
  change At (a := a) l u1 426 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 424,fetchWidth (address l.actualEntry 424) 424,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have sp : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have flag : HasWord u1 11 1 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 208) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 11) (by decide +kernel)
    (inst426 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 208) sp flag 208 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 426 u1 (a.physical (cell .linuxRV a.b 208)) 8 ((1 : Address).setWidth (8*8))
  change At (a := a) l u2 428 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 426,fetchWidth (address l.actualEntry 426) 426,
    [(.write,reg u1 .x2+208,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp] at r1
  have mem := slot_store (off := 426) (w := 1) (s := u1) e slot
  have pushed := bank.push (i := 208) (w := 1) g (by decide) (by decide) (by simp [dataSlots,saved]) mem
  have h1 : Active l a u1 426 n := h.regNext p1 (by decide)
  have h2 : Active l a u2 428 n := h1.storeNext p2
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst428 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2.sp 208 rfl
  let u3 := regStep l.actualEntry 428 u2 10 (cell .linuxRV a.b 208)
  change At (a := a) l u3 430 at p3
  have h3 : Active l a u3 430 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 428,fetchWidth (address l.actualEntry 428) 428,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg0 : HasWord u3 10 (cell .linuxRV a.b 208) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst430 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 216 rfl
  let u4 := regStep l.actualEntry 430 u3 11 (cell .linuxRV a.b 216)
  change At (a := a) l u4 432 at p4
  have h4 : Active l a u4 432 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 430,fetchWidth (address l.actualEntry 430) 430,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg1 : HasWord u4 11 (cell .linuxRV a.b 216) := word_set (validReg _ (by decide)) _
  exact ⟨u4,r0.append (r1.append (r2.append r3)),h4,pushed,arg0.regKeep (by decide),arg1⟩

end Quic.FramesOut.RISCV64
