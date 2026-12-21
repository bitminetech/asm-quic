import Proofs.QuicStreamTellRISCV64Select

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def sizeDataLog (b : Buffers) : List Event :=
  [⟨address b.entry 250,fetchWidth (address b.entry 250) 250,[]⟩,
   ⟨address b.entry 254,fetchWidth (address b.entry 254) 254,[]⟩]

theorem sizeDataScope (e : Loaded l a) : Scoped .linuxRV a.b (sizeDataLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 250)
    (by change 250 + _ ≤ 900;have := (fw 250).2;omega) (fw 250).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 254)
    (by change 254 + _ ≤ 900;have := (fw 254).2;omega) (fw 254).1 noAccess) ?_
  exact .empty

def sizeSlots (_n : Nat) (slots : List (Nat × Address)) := slots

def Selected (t : RAMMachine) (n : Nat) : Prop := HasWord t 22 (BitVec.ofNat 64 n)

theorem sizeData (e : Loaded l a) {u0 : RAMMachine} {n : Nat} {off ptr : Address}
    {m : Bytes} {slots : List (Nat × Address)}
    (act : Active l a u0 sizePC) (bank : Installed .linuxRV a.b m (bytes a u0) slots)
    (head : HeadReg u0 off) (base : BlockReg u0 ptr)
    (amount : HasWord u0 22 (BitVec.ofNat 64 n)) :
    ∃ t, Path engine .linuxRV a.b (sizeDataLog a.b) u0 t ∧
      Active l a t (tagPC .data) ∧ Installed .linuxRV a.b m (bytes a t) (sizeSlots n slots) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Selected t n ∧ HasWord t 11 (BitVec.ofNat 64 (dataBytes n)) := by
  obtain ⟨p0,sp,arena,actions,stream,conn,freed⟩ := act
  unfold HeadReg at head
  unfold BlockReg at base
  obtain ⟨mv0,p1⟩ := one_addi e (off := 250) p0 (src := 22) (dst := 11) (by decide +kernel)
    (inst250 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ amount 39 rfl
  let u1 := regStep l.actualEntry 250 u0 11 (BitVec.ofNat 64 n + 39)
  change At (a := a) l u1 254 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 250,
    fetchWidth (address l.actualEntry 250) 250,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 11 (BitVec.ofNat 64 n + 39) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 254) p1 (src := 11) (dst := 11) (by decide +kernel)
    (inst254 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 (-8) rfl
  let u2 := regStep l.actualEntry 254 u1 11 ((BitVec.ofNat 64 n + 39) &&& (-8))
  change At (a := a) l u2 256 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 254,
    fetchWidth (address l.actualEntry 254) 254,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 ((BitVec.ofNat 64 n + 39) &&& (-8)) := word_set (validReg _ (by decide)) _
  rw [dataWord] at h2
  refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_,?_⟩,bank,?_,?_,?_,h2⟩
  all_goals
    iterate 2 (apply HasWord.regKeep _ (by decide))
    assumption

end Quic.StreamTell.RISCV64
