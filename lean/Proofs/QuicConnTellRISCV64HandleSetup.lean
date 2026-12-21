import Proofs.QuicConnTellRISCV64ConnExecute
import Proofs.QuicConnTellRISCV64ConnectSites
import Proofs.QuicConnTellRISCV64ClosingSites
import Proofs.QuicConnTellRISCV64Allocate
import Proofs.QuicConnTellListWrite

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

variable {closing : Bool} {record : Address}

def handleStart (j : Bool) := callOffset (handleCall j) - 8

def handleSetupLog (b : Buffers) (j : Bool) : List Event :=
  [⟨address b.entry (handleStart j),fetchWidth (address b.entry (handleStart j)) (handleStart j),[]⟩,
   ⟨address b.entry (handleStart j+2),fetchWidth (address b.entry (handleStart j+2)) (handleStart j+2),[]⟩,
   ⟨address b.entry (handleStart j+4),fetchWidth (address b.entry (handleStart j+4)) (handleStart j+4),[]⟩]

theorem handleSetupScope (e : Loaded l a) (j : Bool) :
    Scoped .linuxRV a.b (handleSetupLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧
      fetchWidth (address a.b.entry d) d ≤ 4 := by unfold fetchWidth;split <;> decide
  have bound : handleStart j ≤ 456 := by cases j <;> decide
  refine Scoped.cons (g.observed (d := (handleStart j)) (by change _ ≤ 536;have := (fw (handleStart j)).2;omega) (fw (handleStart j)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+2)) (by change _ ≤ 536;have := (fw (handleStart j+2)).2;omega) (fw (handleStart j+2)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (handleStart j+4)) (by change _ ≤ 536;have := (fw (handleStart j+4)).2;omega) (fw (handleStart j+4)).1 noAccess) ?_
  exact .empty

structure HandleArgs (l : Load .linuxRV) (a : Invocation) (closing : Bool) (record : Address) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset (handleCall closing))
  arena : HasWord s 10 a.b.arena
  slot : HasWord s 11 a.b.connection
  output : HasWord s 12 (record+16)

theorem setupHandle (e : Loaded l a) (act : Active l a s (handleStart closing))
    (ptr : HasWord s 18 record) :
    ∃ t, Path engine .linuxRV a.b (handleSetupLog a.b closing) s t ∧
      HandleArgs l a closing record t ∧ bytes a t = bytes a s ∧
      HasWord t 18 record := by
  cases closing
  · let u0 := s
    have p0 : At (a := a) l u0 118 := act.atSite
    obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
      (inst118 u0 (e.controls _ p0.frame).2.1)
      (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl act.arena rfl
    rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv0 p1
    let u1 := regStep l.actualEntry 118 u0 10 (a.b.arena)
    change At (a := a) l u1 120 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 118,
      fetchWidth (address l.actualEntry 118) 118,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    have h1 : HasWord u1 10 (a.b.arena) := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 9) (dst := 11) (by decide +kernel)
      (inst120 u1 (e.controls _ p1.frame).2.1)
      (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (act.connection.regKeep (by decide)) rfl
    rw [show (0 : Address) + a.b.connection = a.b.connection by simp] at mv1 p2
    let u2 := regStep l.actualEntry 120 u1 11 (a.b.connection)
    change At (a := a) l u2 122 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 120,
      fetchWidth (address l.actualEntry 120) 120,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h2 : HasWord u2 11 (a.b.connection) := word_set (validReg _ (by decide)) _
    obtain ⟨mv2,p3⟩ := one_addi e (off := 122) p2 (src := 18) (dst := 12) (by decide +kernel)
      (inst122 u2 (e.controls _ p2.frame).2.2)
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((ptr.regKeep (by decide)).regKeep (by decide)) 16 rfl
    let u3 := regStep l.actualEntry 122 u2 12 (record + 16)
    change At (a := a) l u3 126 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 122,
      fetchWidth (address l.actualEntry 122) 122,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 12 (record + 16) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .x10 ∧ xreg k ≠ .x11 ∧ xreg k ≠ .x12) : HasWord u3 k v :=
      ((src.regKeep (dst := 10) ok.1).regKeep (dst := 11) ok.2.1).regKeep ok.2.2
    exact ⟨u3,r0.append (r1.append r2),⟨⟨p3,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.reserve (by decide),
      keep _ _ act.connection (by decide)⟩,
      (h1.regKeep (dst := 11) (by decide)).regKeep (by decide),h2.regKeep (by decide),h3⟩,
      rfl,keep _ _ ptr (by decide)⟩
  · let u0 := s
    have p0 : At (a := a) l u0 456 := act.atSite
    obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
      (inst456 u0 (e.controls _ p0.frame).2.1)
      (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl act.arena rfl
    rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv0 p1
    let u1 := regStep l.actualEntry 456 u0 10 (a.b.arena)
    change At (a := a) l u1 458 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 456,
      fetchWidth (address l.actualEntry 456) 456,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    have h1 : HasWord u1 10 (a.b.arena) := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 9) (dst := 11) (by decide +kernel)
      (inst458 u1 (e.controls _ p1.frame).2.1)
      (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (act.connection.regKeep (by decide)) rfl
    rw [show (0 : Address) + a.b.connection = a.b.connection by simp] at mv1 p2
    let u2 := regStep l.actualEntry 458 u1 11 (a.b.connection)
    change At (a := a) l u2 460 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 458,
      fetchWidth (address l.actualEntry 458) 458,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h2 : HasWord u2 11 (a.b.connection) := word_set (validReg _ (by decide)) _
    obtain ⟨mv2,p3⟩ := one_addi e (off := 460) p2 (src := 18) (dst := 12) (by decide +kernel)
      (inst460 u2 (e.controls _ p2.frame).2.2)
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((ptr.regKeep (by decide)).regKeep (by decide)) 16 rfl
    let u3 := regStep l.actualEntry 460 u2 12 (record + 16)
    change At (a := a) l u3 464 at p3
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 460,
      fetchWidth (address l.actualEntry 460) 460,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have h3 : HasWord u3 12 (record + 16) := word_set (validReg _ (by decide)) _
    have keep (k : Nat) (v : Address) (src : HasWord s k v)
        (ok : xreg k ≠ .x10 ∧ xreg k ≠ .x11 ∧ xreg k ≠ .x12) : HasWord u3 k v :=
      ((src.regKeep (dst := 10) ok.1).regKeep (dst := 11) ok.2.1).regKeep ok.2.2
    exact ⟨u3,r0.append (r1.append r2),⟨⟨p3,
      keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.reserve (by decide),
      keep _ _ act.connection (by decide)⟩,
      (h1.regKeep (dst := 11) (by decide)).regKeep (by decide),h2.regKeep (by decide),h3⟩,
      rfl,keep _ _ ptr (by decide)⟩

end Quic.ConnTell.RISCV64
