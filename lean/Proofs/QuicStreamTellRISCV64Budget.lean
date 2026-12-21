import Proofs.QuicStreamTellPortion
import Proofs.QuicStreamTellRISCV64PortionSites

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

def limitLog (b : Buffers) (x : Segment) : List Event :=
  [⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩,
   ⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[(.read,blockPtr b x+16,8)]⟩]

theorem limitScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped .linuxRV a.b (limitLog a.b x) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 900;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 238)
    (by change 238 + _ ≤ 900;have := (fw 238).2;omega) (fw 238).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 900;have := (fw 240).2;omega) (fw 240).1 (singleAccess
      (x := (.read,blockPtr a.b x+16,8)) (show reads .linuxRV a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  exact .empty

def selectPC : Nat := 244

theorem readLimit (e : Loaded l a) {u0 : RAMMachine} {room : Nat} {x : Segment}
    (act : Active l a u0 (roomFitsPC .data))
    (enough : 40 ≤ room) (available : HasWord u0 10 (BitVec.ofNat 64 room))
    (head : HeadReg u0 (BitVec.ofNat 64 x.block)) (ptr : BlockReg u0 (blockPtr a.b x))
    (span : BlockSpan a.b x)
    (len : Quic.StreamFree.Registered.wordAt (bytes a u0) (blockPtr a.b x+16) = BitVec.ofNat 64 x.data.length) :
    ∃ t, Path engine .linuxRV a.b (limitLog a.b x) u0 t ∧
      (bytes a t) = (bytes a u0) ∧ Active l a t selectPC ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧
      HasWord t 21 (BitVec.ofNat 64 (budget room)) ∧ HasWord t 22 (BitVec.ofNat 64 x.data.length) := by
  have g := e.geometry
  have rd := span.field g (d := 16) (by decide)
  obtain ⟨p0,sp,arena,actions,stream,conn,freed⟩ := act
  unfold HeadReg at head
  unfold BlockReg at ptr
  obtain ⟨mv0,p1⟩ := one_andi e (off := 234) p0 (src := 10) (dst := 21) (by decide +kernel)
    (inst234 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ available (-8) rfl
  let u1 := regStep l.actualEntry 234 u0 21 (BitVec.ofNat 64 room &&& (-8))
  change At (a := a) l u1 238 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 234,
    fetchWidth (address l.actualEntry 234) 234,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 21 (BitVec.ofNat 64 room &&& (-8)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 238) p1 (src := 21) (dst := 21) (by decide +kernel)
    (inst238 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 (-32) rfl
  let u2 := regStep l.actualEntry 238 u1 21 ((BitVec.ofNat 64 room &&& (-8)) + (-32))
  change At (a := a) l u2 240 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 238,
    fetchWidth (address l.actualEntry 238) 238,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 21 ((BitVec.ofNat 64 room &&& (-8)) + (-32)) := word_set (validReg _ (by decide)) _
  have ptr2 : HasWord u2 20 (blockPtr a.b x) :=
    (ptr.regKeep (dst := 21) (by decide)).regKeep (by decide)
  have place : reg u2 .x20 = blockPtr a.b x := by
    change u2.regs.get? .x20 = some (blockPtr a.b x) at ptr2
    simp [reg,ptr2]
  have access : canRead a.b (blockPtr a.b x+16) 8 :=
    ⟨by decide,span.fieldAlign g (d := 16) (by decide) (by decide),.inl rd⟩
  have val : mappedBytes (mapping a u2) (blockPtr a.b x+16) 8 = BitVec.ofNat 64 x.data.length :=
    (mappedWord (s := u2) (subvalid g.state rd) rfl).trans len
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 20) (dst := 22) (by decide +kernel)
    (inst240 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr2 16 rfl
    (blockPtr a.b x+16) rfl access (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv2 p3
  let u3 := regStep l.actualEntry 240 u2 22 (BitVec.ofNat 64 x.data.length)
  change At (a := a) l u3 244 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 240,
    fetchWidth (address l.actualEntry 240) 240,[(.read,reg u2 .x20+16,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,place] at r2
  have high : HasWord u2 21 (BitVec.ofNat 64 (budget room)) := by
    rw [← budgetWord enough,BitVec.sub_eq_add_neg];exact h2
  refine ⟨u3,r0.append (r1.append r2),rfl,⟨p3,?_,?_,?_,?_,?_,?_⟩,?_,
    ptr2.regKeep (by decide),high.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  all_goals
    iterate 3 (apply HasWord.regKeep _ (by decide))
    assumption

end Quic.StreamTell.RISCV64
