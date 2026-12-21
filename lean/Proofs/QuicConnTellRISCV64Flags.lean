import Proofs.QuicConnTellDetails
import Proofs.QuicConnTellRISCV64RecordFields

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

open Quic.StreamFree.Registered (wordAt written)
variable {v : Address} {m : Bytes} {slots : List (Nat × Address)}

def announcedLog (b : Buffers) : List Event :=
  [⟨address b.entry 210,fetchWidth (address b.entry 210) 210,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 214,fetchWidth (address b.entry 214) 214,[]⟩,
   ⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[]⟩,
   ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[(.write,b.connection+72,8)]⟩]

theorem announcedScope (e : Loaded l a) : Scoped .linuxRV a.b (announcedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 210)
    (by change 210 + _ ≤ 536;have := (fw 210).2;omega) (fw 210).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 214)
    (by change 214 + _ ≤ 536;have := (fw 214).2;omega) (fw 214).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 218)
    (by change 218 + _ ≤ 536;have := (fw 218).2;omega) (fw 218).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by change 222 + _ ≤ 536;have := (fw 222).2;omega) (fw 222).1 (singleAccess
      (x := (.write,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  exact .empty

theorem announcedStep (e : Loaded l a) (act : Active l a s 210)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+72) = v) :
    ∃ t, Path engine .linuxRV a.b (announcedLog a.b) s t ∧
      Active l a t 226 ∧
      Installed .linuxRV a.b (written m (a.b.connection+72) ((v ||| 1) &&& ~~~2)) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have wr : writes .linuxRV a.b (a.b.connection+72) 8 := .inl hit
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+72 = a.b.connection+72 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+72) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst210 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 72 rfl
    (a.b.connection+72) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 210 u0 5 v
  change At (a := a) l u1 214 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 210,fetchWidth (address l.actualEntry 210) 210,
    [(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_ori e (off := 214) p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst214 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 1 rfl
  let u2 := regStep l.actualEntry 214 u1 5 (v ||| 1)
  change At (a := a) l u2 218 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 214,
    fetchWidth (address l.actualEntry 214) 214,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (v ||| 1) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_andi e (off := 218) p2 (src := 5) (dst := 5) (by decide +kernel)
    (inst218 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2 4093 rfl
  let u3 := regStep l.actualEntry 218 u2 5 (((v ||| 1) &&& ~~~2))
  change At (a := a) l u3 222 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 218,
    fetchWidth (address l.actualEntry 218) 218,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 5 (((v ||| 1) &&& ~~~2)) := word_set (validReg _ (by decide)) _
  have hold : HasWord u3 9 a.b.connection := by
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact act.connection
  have ok : canWrite a.b (a.b.connection+72) 8 :=
    ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),wr⟩
  obtain ⟨ms,p4⟩ := one_store8 e p3 (base := 9) (src := 5) (by decide +kernel)
    (inst222 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+72) hold h3 72 rfl rfl ok ok.2.1
  let u4 := storeStep l.actualEntry 222 u3 (a.physical (a.b.connection+72)) 8
    (((v ||| 1) &&& ~~~2).setWidth (8*8))
  change At (a := a) l u4 226 at p4
  have r3 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 222,fetchWidth (address l.actualEntry 222) 222,
    [(.write,reg u3 .x9+72,8)]⟩] u3 u4 at r3
  have target : reg u3 .x9 = a.b.connection := by
    have h : u3.regs.get? .x9 = some a.b.connection := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r3
  have store := slot_store (off := 222) (w := ((v ||| 1) &&& ~~~2)) (s := u3) e ⟨ok,subvalid g.state hit⟩
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨p4,?_,?_,?_,?_,?_⟩,bank.updateFlags g store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 3 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def goneLog (b : Buffers) : List Event :=
  [⟨address b.entry 492,fetchWidth (address b.entry 492) 492,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[]⟩,
   ⟨address b.entry 500,fetchWidth (address b.entry 500) 500,[(.write,b.connection+72,8)]⟩]

theorem goneScope (e : Loaded l a) : Scoped .linuxRV a.b (goneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 492)
    (by change 492 + _ ≤ 536;have := (fw 492).2;omega) (fw 492).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by change 496 + _ ≤ 536;have := (fw 496).2;omega) (fw 496).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by change 500 + _ ≤ 536;have := (fw 500).2;omega) (fw 500).1 (singleAccess
      (x := (.write,a.b.connection+72,8)) (.inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  exact .empty

theorem goneStep (e : Loaded l a) (act : Active l a s 492)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+72) = v) :
    ∃ t, Path engine .linuxRV a.b (goneLog a.b) s t ∧
      Active l a t 504 ∧
      Installed .linuxRV a.b (written m (a.b.connection+72) (v &&& ~~~4)) (bytes a t) slots := by
  have g := e.geometry
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have wr : writes .linuxRV a.b (a.b.connection+72) 8 := .inl hit
  let u0 := s
  have p0 := act.atSite
  have loc : reg u0 .x9+72 = a.b.connection+72 := by
    have h : u0.regs.get? .x9 = some a.b.connection := act.connection
    simp [reg,h]
  have rd : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),.inl hit⟩
  have val : mappedBytes (mapping a u0) (a.b.connection+72) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans input
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst492 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.connection 72 rfl
    (a.b.connection+72) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 492 u0 5 v
  change At (a := a) l u1 496 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 492,fetchWidth (address l.actualEntry 492) 492,
    [(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 v := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 496) p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst496 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 4091 rfl
  let u2 := regStep l.actualEntry 496 u1 5 ((v &&& ~~~4))
  change At (a := a) l u2 500 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 496,
    fetchWidth (address l.actualEntry 496) 496,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 ((v &&& ~~~4)) := word_set (validReg _ (by decide)) _
  have hold : HasWord u2 9 a.b.connection := by
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact act.connection
  have ok : canWrite a.b (a.b.connection+72) 8 :=
    ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),wr⟩
  obtain ⟨ms,p3⟩ := one_store8 e p2 (base := 9) (src := 5) (by decide +kernel)
    (inst500 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+72) hold h2 72 rfl rfl ok ok.2.1
  let u3 := storeStep l.actualEntry 500 u2 (a.physical (a.b.connection+72)) 8
    ((v &&& ~~~4).setWidth (8*8))
  change At (a := a) l u3 504 at p3
  have r2 := ms.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 500,fetchWidth (address l.actualEntry 500) 500,
    [(.write,reg u2 .x9+72,8)]⟩] u2 u3 at r2
  have target : reg u2 .x9 = a.b.connection := by
    have h : u2.regs.get? .x9 = some a.b.connection := hold
    simp [reg,h]
  rw [← e.located.entry,target] at r2
  have store := slot_store (off := 500) (w := (v &&& ~~~4)) (s := u2) e ⟨ok,subvalid g.state hit⟩
  refine ⟨u3,r0.append (r1.append (r2)),⟨p3,?_,?_,?_,?_,?_⟩,bank.updateFlags g store⟩
  all_goals
    apply HasWord.storeKeep
    iterate 2 apply HasWord.regKeep _ (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

end Quic.ConnTell.RISCV64
