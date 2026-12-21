import Proofs.QuicConnTellRecord
import Proofs.QuicConnTellRISCV64PublishCopy
import Proofs.QuicConnTellRISCV64IdentitySites

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {record : Address} {m : Bytes} {slots : List (Nat × Address)} {n : Nat}

def socketArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[]⟩,
   ⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[]⟩,
   ⟨address b.entry 166,fetchWidth (address b.entry 166) 166,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[(.write,cell .linuxRV b (countSlot .linuxRV),8)]⟩,
   ⟨address b.entry 172,fetchWidth (address b.entry 172) 172,[]⟩]

theorem socketArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (socketArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 158)
    (by change 158 + _ ≤ 536;have := (fw 158).2;omega) (fw 158).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 162)
    (by change 162 + _ ≤ 536;have := (fw 162).2;omega) (fw 162).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 166)
    (by change 166 + _ ≤ 536;have := (fw 166).2;omega) (fw 166).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 536;have := (fw 170).2;omega) (fw 170).1 (singleAccess
      (x := (.write,cell .linuxRV a.b (countSlot .linuxRV),8)) (g.cellWrite (roomFit _)))) ?_
  refine Scoped.cons (g.observed (d := 172)
    (by change 172 + _ ≤ 536;have := (fw 172).2;omega) (fw 172).1 noAccess) ?_
  exact .empty

theorem socketArgs (e : Loaded l a) (act : Active l a s 158)
    (ptr : HasWord s 18 record) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : CopySpace .linuxRV slots) :
    ∃ t, Path engine .linuxRV a.b (socketArgsLog a.b) s t ∧
      CopyArgs l a (socketMove a.b record) 32 t ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b m (bytes a t) (copySlots a 32 slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l u0 158 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 158) p0 (src := 18) (dst := 10) (by decide +kernel)
    (inst158 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ptr 48 rfl
  let u1 := regStep l.actualEntry 158 u0 10 (record+48)
  change At (a := a) l u1 162 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 158,
    fetchWidth (address l.actualEntry 158) 158,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (record+48) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 162) p1 (src := 9) (dst := 11) (by decide +kernel)
    (inst162 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (act.connection.regKeep (by decide)) 40 rfl
  let u2 := regStep l.actualEntry 162 u1 11 (a.b.connection+40)
  change At (a := a) l u2 166 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 162,
    fetchWidth (address l.actualEntry 162) 162,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (a.b.connection+40) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e (off := 166) p2 (src := 0) (dst := 12) (by decide +kernel)
    (inst166 u2 (e.controls _ p2.frame).2.2)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 32 rfl
  let u3 := regStep l.actualEntry 166 u2 12 (32)
  change At (a := a) l u3 170 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 166,
    fetchWidth (address l.actualEntry 166) 166,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 12 (32) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact act.sp
  have w3 : HasWord u3 12 (BitVec.ofNat 64 32) := by
    exact h3
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 12) (by decide +kernel)
    (inst170 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp3 w3 112 rfl rfl slot.1 slot.1.2.1
  let u4 := storeStep l.actualEntry 170 u3 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 32).setWidth (8*8))
  change At (a := a) l u4 172 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 170,fetchWidth (address l.actualEntry 170) 170,
    [(.write,reg u3 .x2+112,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 sp3] at r3
  have store := slot_store (off := 170) (w := BitVec.ofNat 64 32) (s := u3) e slot
  obtain ⟨mv4,p5⟩ := one_addi e (off := 172) p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst172 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp3.storeKeep 112 rfl
  let u5 := regStep l.actualEntry 172 u4 12 (cell .linuxRV a.b 112)
  change At (a := a) l u5 174 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 172,
    fetchWidth (address l.actualEntry 172) 172,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 12 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  have keep (k : Nat) (v : Address) (src : HasWord s k v)
      (ok : xreg k ≠ .x10 ∧ xreg k ≠ .x11 ∧ xreg k ≠ .x12) : HasWord u5 k v := by
    apply HasWord.regKeep _ ok.2.2
    apply HasWord.storeKeep
    apply HasWord.regKeep _ ok.2.2
    apply HasWord.regKeep _ ok.2.1
    exact src.regKeep ok.1
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨p5,
    keep _ _ act.sp (by decide),
    keep _ _ act.arena (by decide),
    keep _ _ act.actions (by decide),
    keep _ _ act.reserve (by decide),
    keep _ _ act.connection (by decide)⟩,?_,?_,h5⟩,
    keep _ _ ptr (by decide),bank.push g (roomFit _) (by decide) fresh store⟩
  · apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact h1
  · apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    exact h2.regKeep (by decide)

def keyArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 190,fetchWidth (address b.entry 190) 190,[]⟩,
   ⟨address b.entry 194,fetchWidth (address b.entry 194) 194,[]⟩,
   ⟨address b.entry 198,fetchWidth (address b.entry 198) 198,[]⟩,
   ⟨address b.entry 202,fetchWidth (address b.entry 202) 202,[(.write,cell .linuxRV b (countSlot .linuxRV),8)]⟩,
   ⟨address b.entry 204,fetchWidth (address b.entry 204) 204,[]⟩]

theorem keyArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (keyArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 190)
    (by change 190 + _ ≤ 536;have := (fw 190).2;omega) (fw 190).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 194)
    (by change 194 + _ ≤ 536;have := (fw 194).2;omega) (fw 194).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 198)
    (by change 198 + _ ≤ 536;have := (fw 198).2;omega) (fw 198).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 202)
    (by change 202 + _ ≤ 536;have := (fw 202).2;omega) (fw 202).1 (singleAccess
      (x := (.write,cell .linuxRV a.b (countSlot .linuxRV),8)) (g.cellWrite (roomFit _)))) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by change 204 + _ ≤ 536;have := (fw 204).2;omega) (fw 204).1 noAccess) ?_
  exact .empty

theorem keyArgs (e : Loaded l a) (act : Active l a s 190)
    (ptr : HasWord s 18 record) (len : HasWord s 12 (BitVec.ofNat 64 n))
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : CopySpace .linuxRV slots) :
    ∃ t, Path engine .linuxRV a.b (keyArgsLog a.b) s t ∧
      CopyArgs l a (keyMove a.b record) n t ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b m (bytes a t) (copySlots a n slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l u0 190 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 190) p0 (src := 18) (dst := 10) (by decide +kernel)
    (inst190 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ptr 88 rfl
  let u1 := regStep l.actualEntry 190 u0 10 (record+88)
  change At (a := a) l u1 194 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 190,
    fetchWidth (address l.actualEntry 190) 190,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (record+88) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 194) p1 (src := 9) (dst := 11) (by decide +kernel)
    (inst194 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (act.connection.regKeep (by decide)) 2047 rfl
  let u2 := regStep l.actualEntry 194 u1 11 (a.b.connection+2047)
  change At (a := a) l u2 198 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 194,
    fetchWidth (address l.actualEntry 194) 194,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e (off := 198) p2 (src := 11) (dst := 11) (by decide +kernel)
    (inst198 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2 345 rfl
  rw [show a.b.connection+2047+sign_extend (m := 64) (345 : BitVec 12) = a.b.connection+2392 by rw [BitVec.add_assoc];rfl] at mv2 p3
  let u3 := regStep l.actualEntry 198 u2 11 (a.b.connection+2392)
  change At (a := a) l u3 202 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 198,
    fetchWidth (address l.actualEntry 198) 198,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 11 (a.b.connection+2392) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact act.sp
  have w3 : HasWord u3 12 (BitVec.ofNat 64 n) := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact len
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 12) (by decide +kernel)
    (inst202 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp3 w3 112 rfl rfl slot.1 slot.1.2.1
  let u4 := storeStep l.actualEntry 202 u3 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l u4 204 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 202,fetchWidth (address l.actualEntry 202) 202,
    [(.write,reg u3 .x2+112,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 sp3] at r3
  have store := slot_store (off := 202) (w := BitVec.ofNat 64 n) (s := u3) e slot
  obtain ⟨mv4,p5⟩ := one_addi e (off := 204) p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst204 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp3.storeKeep 112 rfl
  let u5 := regStep l.actualEntry 204 u4 12 (cell .linuxRV a.b 112)
  change At (a := a) l u5 206 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 204,
    fetchWidth (address l.actualEntry 204) 204,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 12 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  have keep (k : Nat) (v : Address) (src : HasWord s k v)
      (ok : xreg k ≠ .x10 ∧ xreg k ≠ .x11 ∧ xreg k ≠ .x12) : HasWord u5 k v := by
    apply HasWord.regKeep _ ok.2.2
    apply HasWord.storeKeep
    apply HasWord.regKeep _ ok.2.1
    apply HasWord.regKeep _ ok.2.1
    exact src.regKeep ok.1
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨p5,
    keep _ _ act.sp (by decide),
    keep _ _ act.arena (by decide),
    keep _ _ act.actions (by decide),
    keep _ _ act.reserve (by decide),
    keep _ _ act.connection (by decide)⟩,?_,?_,h5⟩,
    keep _ _ ptr (by decide),bank.push g (roomFit _) (by decide) fresh store⟩
  · apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact h1
  · apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    exact h3

end Quic.ConnTell.RISCV64
