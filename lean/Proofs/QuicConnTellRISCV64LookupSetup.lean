import Proofs.QuicConnTellRISCV64WalkerSites
import Proofs.QuicConnTellRISCV64LookupExecute
import Proofs.QuicConnTellRISCV64CopySetup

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

def lookupSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 262,fetchWidth (address b.entry 262) 262,[]⟩,
   ⟨address b.entry 264,fetchWidth (address b.entry 264) 264,[(.write,scratchAt .linuxRV b 16,8)]⟩,
   ⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[]⟩,
   ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩,
   ⟨address b.entry 272,fetchWidth (address b.entry 272) 272,[]⟩]

theorem lookupSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (lookupSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 262)
    (by change 262 + _ ≤ 536;have := (fw 262).2;omega) (fw 262).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by change 264 + _ ≤ 536;have := (fw 264).2;omega) (fw 264).1 (singleAccess
      (x := (.write,scratchAt .linuxRV a.b 16,8)) (g.cellWrite (inputFit _)))) ?_
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 536;have := (fw 266).2;omega) (fw 266).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 536;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by change 272 + _ ≤ 536;have := (fw 272).2;omega) (fw 272).1 noAccess) ?_
  exact .empty

variable {idx : Nat} {m : Bytes} {slots : List (Nat × Address)}

structure LookupArgs (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  active : Active l a s 274
  table : HasWord s 10 (a.b.arena+928)
  index : HasWord s 11 (scratchAt .linuxRV a.b 16)
  output : HasWord s 12 (scratchAt .linuxRV a.b 24)

theorem setupLookup (e : Loaded l a) (act : Active l a s 262)
    (ptr : HasWord s 18 (StreamFree.word idx))
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset .linuxRV+16+8 ≤ d ∨ d+8 ≤ sharedOffset .linuxRV+16) :
    ∃ t, Path engine .linuxRV a.b (lookupSetupLog a.b) s t ∧
      LookupArgs l a t ∧ Installed .linuxRV a.b m (bytes a t)
        ((sharedOffset .linuxRV+16,StreamFree.word idx)::slots) := by
  have g := e.geometry
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 18) (dst := 10) (by decide +kernel)
    (inst262 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ptr rfl
  rw [show (0 : Address)+StreamFree.word idx = StreamFree.word idx by simp] at mv0 p1
  let u1 := regStep l.actualEntry 262 u0 10 (StreamFree.word idx)
  change At (a := a) l u1 264 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 262,
    fetchWidth (address l.actualEntry 262) 262,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (StreamFree.word idx) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have slot := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 10) (by decide +kernel)
    (inst264 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 128) sp1 h1 128 rfl rfl slot.1 slot.1.2.1
  let u2 := storeStep l.actualEntry 264 u1 (a.physical (cell .linuxRV a.b 128)) 8
    ((StreamFree.word idx).setWidth (8*8))
  change At (a := a) l u2 266 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 264,fetchWidth (address l.actualEntry 264) 264,
    [(.write,reg u1 .x2+128,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have store := slot_store (off := 264) (w := StreamFree.word idx) (s := u1) e slot
  have ar2 : HasWord u2 25 a.b.arena := (act.arena.regKeep (by decide)).storeKeep
  have sp3 : HasWord (regStep l.actualEntry 266 u2 10 (a.b.arena+928)) 2 (a.b.fp .linuxRV) :=
    sp1.storeKeep.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_addi e (off := 266) p2 (src := 25) (dst := 10) (by decide +kernel)
    (inst266 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ar2 928 rfl
  let u3 := regStep l.actualEntry 266 u2 10 (a.b.arena+928)
  change At (a := a) l u3 270 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 266,
    fetchWidth (address l.actualEntry 266) 266,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 10 (a.b.arena+928) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e (off := 270) p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst270 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp3 128 rfl
  let u4 := regStep l.actualEntry 270 u3 11 (cell .linuxRV a.b 128)
  change At (a := a) l u4 272 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 270,
    fetchWidth (address l.actualEntry 270) 270,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 11 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e (off := 272) p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst272 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (sp3.regKeep (by decide)) 136 rfl
  let u5 := regStep l.actualEntry 272 u4 12 (cell .linuxRV a.b 136)
  change At (a := a) l u5 274 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 272,
    fetchWidth (address l.actualEntry 272) 272,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 12 (cell .linuxRV a.b 136) := word_set (validReg _ (by decide)) _
  have keep (j : Nat) (v : Address) (src : HasWord s j v)
      (ok : xreg j ≠ .x10 ∧ xreg j ≠ .x11 ∧ xreg j ≠ .x12) : HasWord u5 j v := by
    apply HasWord.regKeep _ ok.2.2
    apply HasWord.regKeep _ ok.2.1
    apply HasWord.regKeep _ ok.1
    apply HasWord.storeKeep
    exact src.regKeep ok.1
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨p5,keep _ _ act.sp (by decide),keep _ _ act.arena (by decide),keep _ _ act.actions (by decide),
      keep _ _ act.reserve (by decide),keep _ _ act.connection (by decide)⟩,
      by apply HasWord.regKeep _ (by decide);exact h3.regKeep (by decide),h4.regKeep (by decide),h5⟩,
    bank.push g (inputFit _) (by decide) fresh store⟩

end Quic.ConnTell.RISCV64
