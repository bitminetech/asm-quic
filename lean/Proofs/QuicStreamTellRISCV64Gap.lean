import Proofs.QuicStreamTellRISCV64Head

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

def gapLog (b : Buffers) (x : Segment) : List Event :=
  [⟨address b.entry 198,fetchWidth (address b.entry 198) 198,[]⟩,
   ⟨address b.entry 202,fetchWidth (address b.entry 202) 202,[(.read,blockPtr b x+8,8)]⟩,
   ⟨address b.entry 206,fetchWidth (address b.entry 206) 206,[(.read,b.stream+312,8)]⟩,
   ⟨address b.entry 210,fetchWidth (address b.entry 210) 210,[]⟩]

theorem gapScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped .linuxRV a.b (gapLog a.b x) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 198)
    (by change 198 + _ ≤ 900;have := (fw 198).2;omega) (fw 198).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 202)
    (by change 202 + _ ≤ 900;have := (fw 202).2;omega) (fw 202).1 (singleAccess
      (x := (.read,blockPtr a.b x+8,8)) (show reads .linuxRV a.b (blockPtr a.b x+8) 8 from .inl (span.field g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 206)
    (by change 206 + _ ≤ 900;have := (fw 206).2;omega) (fw 206).1 (singleAccess
      (x := (.read,a.b.stream+312,8)) (show reads .linuxRV a.b (a.b.stream+312) 8 from .inl (g.streamRead (d := 312) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 210)
    (by change 210 + _ ≤ 900;have := (fw 210).2;omega) (fw 210).1 noAccess) ?_
  exact .empty

def gapPC (v w : Address) := if v = w then roomStart .data else finalPC

def BlockReg (t : RAMMachine) (addr : Address) := HasWord t 20 addr

theorem checkGap (e : Loaded l a) {u0 : RAMMachine} {v w : Address} {x : Segment}
    (act : Active l a u0 inspectPC)
    (head : HeadReg u0 (BitVec.ofNat 64 x.block)) (span : BlockSpan a.b x)
    (offset : Quic.StreamFree.Registered.wordAt (bytes a u0) (blockPtr a.b x+8) = v)
    (cursor : Quic.StreamFree.Registered.wordAt (bytes a u0) (a.b.stream+312) = w) :
    ∃ t, Path engine .linuxRV a.b (gapLog a.b x) u0 t ∧
      (bytes a t) = (bytes a u0) ∧ Active l a t (gapPC v w) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) := by
  have g := e.geometry
  have off := span.field g (d := 8) (by decide)
  have cur := g.streamRead (n := 8) (d := 312) (by decide) (by decide)
  obtain ⟨p0,sp,arena,actions,stream,conn,freed⟩ := act
  unfold HeadReg at head
  obtain ⟨mv0,p1⟩ := one_add e (off := 198) p0 (lhs := 25) (rhs := 19) (dst := 20)
    (by decide +kernel) (inst198 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ arena head rfl
  let u1 := regStep l.actualEntry 198 u0 20 (blockPtr a.b x)
  change At (a := a) l u1 202 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 198,
    fetchWidth (address l.actualEntry 198) 198,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have ptr : HasWord u1 20 (blockPtr a.b x) := word_set (validReg _ (by decide)) _
  have base : HasWord u1 18 a.b.stream := stream.regKeep (by decide)
  have place1 : reg u1 .x20 = blockPtr a.b x := by
    have h : u1.regs.get? .x20 = some (blockPtr a.b x) := ptr
    simp [reg,h]
  have access1 : canRead a.b (blockPtr a.b x+8) 8 :=
    ⟨by decide,span.fieldAlign g (d := 8) (by decide) (by decide),.inl off⟩
  have val1 : mappedBytes (mapping a u1) (blockPtr a.b x+8) 8 = v :=
    (mappedWord (s := u1) (subvalid g.state off) rfl).trans offset
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 20) (dst := 5) (by decide +kernel)
    (inst202 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 8 rfl (blockPtr a.b x+8) rfl access1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 202 u1 5 v
  change At (a := a) l u2 206 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 202,
    fetchWidth (address l.actualEntry 202) 202,[(.read,reg u1 .x20+8,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place1] at r1
  have h2 : HasWord u2 5 v := word_set (validReg _ (by decide)) _
  have stream2 : HasWord u2 18 a.b.stream := base.regKeep (by decide)
  have place2 : reg u2 .x18 = a.b.stream := by
    have h : u2.regs.get? .x18 = some (a.b.stream) := stream2
    simp [reg,h]
  have access2 : canRead a.b (a.b.stream+312) 8 :=
    ⟨by decide,g.streamAligned (d := 312) (by decide) (by decide),.inl cur⟩
  have val2 : mappedBytes (mapping a u2) (a.b.stream+312) 8 = w :=
    (mappedWord (s := u2) (subvalid g.state cur) rfl).trans cursor
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 18) (dst := 6) (by decide +kernel)
    (inst206 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ stream2 312 rfl (a.b.stream+312) rfl access2
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 206 u2 6 w
  change At (a := a) l u3 210 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 206,
    fetchWidth (address l.actualEntry 206) 206,[(.read,reg u2 .x18+312,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,place2] at r2
  have h3 : HasWord u3 6 w := word_set (validReg _ (by decide)) _
  have branch := one_branch e p3 (lhs := 5) (rhs := 6) (target := 418) (by decide +kernel)
    (inst210 u3 (e.controls _ p3.frame).2.2) .ne 208 v w
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h2.regKeep (by decide)) h3 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  have ptr3 : HasWord u3 20 (blockPtr a.b x) := (ptr.regKeep (dst := 5) (by decide)).regKeep (by decide)
  by_cases h : v = w
  · rw [gapPC,if_pos h]
    simp only [if_neg (show ¬(v ≠ w) from fun f => f h)] at branch
    obtain ⟨mv3,p4⟩ := branch
    let u4 := skipStep l.actualEntry 210 u3
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 210,
      fetchWidth (address l.actualEntry 210) 210,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    refine ⟨u4,r0.append (r1.append (r2.append r3)),rfl,
      ⟨p4,?_,?_,?_,?_,?_,?_⟩,?_,skip_keeps ptr3 (by decide) (by decide)⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 3 (apply HasWord.regKeep _ (by decide))
      assumption
  · rw [gapPC,if_neg h]
    simp only [if_pos h] at branch
    obtain ⟨mv3,p4⟩ := branch
    let u4 := jumpStep l.actualEntry 210 u3 (address l.actualEntry 418)
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 210,
      fetchWidth (address l.actualEntry 210) 210,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    refine ⟨u4,r0.append (r1.append (r2.append r3)),rfl,
      ⟨p4,?_,?_,?_,?_,?_,?_⟩,?_,jump_keeps ptr3 (by decide) (by decide)⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 3 (apply HasWord.regKeep _ (by decide))
      assumption

end Quic.StreamTell.RISCV64
