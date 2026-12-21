import Proofs.QuicPacketBuildRISCV64Role

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

def budgetLog (b : Buffers) : List Event :=
  [⟨address b.entry 214,fetchWidth (address b.entry 214) 214,[]⟩,
   ⟨address b.entry 216,fetchWidth (address b.entry 216) 216,[]⟩,
   ⟨address b.entry 220,fetchWidth (address b.entry 220) 220,[]⟩,
   ⟨address b.entry 224,fetchWidth (address b.entry 224) 224,[]⟩]

theorem budgetScope (e : Loaded l a) : Scoped .linuxRV a.b (budgetLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 214)
    (by change 214 + _ ≤ 520;have := (fw 214).2;omega) (fw 214).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by change 216 + _ ≤ 520;have := (fw 216).2;omega) (fw 216).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 220)
    (by change 220 + _ ≤ 520;have := (fw 220).2;omega) (fw 220).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by change 224 + _ ≤ 520;have := (fw 224).2;omega) (fw 224).1 noAccess) ?_
  exact .empty

theorem budgetPath (e : Loaded l a) (c : Positioned l a s 214)
    (count : HasWord s 11 (BitVec.ofNat 64 (retryCount a.b))) :
    ∃ t, Path engine .linuxRV a.b (budgetLog a.b) s t ∧
      Positioned l a t (if retryBudget a.b < retryCount a.b then 486 else 228) ∧
      HasWord t 11 (BitVec.ofNat 64 (retryCount a.b)) ∧
      HasWord t 10 (longCursor a.b) := by
  have g := e.geometry
  have h := c.active
  have p0 := h.atSite
  have h0 := h
  have dst0 := c.dst
  have sp0 := c.sprec
  have n0 := count
  obtain ⟨r0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 22) (dst := 10) (by decide +kernel)
    (inst214 s (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl c.dst rfl
  rw [show (0 : Address)+longCursor a.b = longCursor a.b by simp] at r0 p1
  let u1 := regStep l.actualEntry 214 s 10 (longCursor a.b)
  change At (a := a) l u1 216 at p1
  have h1 := h0.regNext p1 (by decide)
  have v1 : HasWord u1 10 (longCursor a.b) := word_set (validReg _ (by decide)) _
  have dst1 : HasWord u1 22 (longCursor a.b) := dst0.regKeep (by decide)
  have sp1 : HasWord u1 24 a.b.sprec := sp0.regKeep (by decide)
  have n1 : HasWord u1 11 (BitVec.ofNat 64 (retryCount a.b)) := n0.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 20) (dst := 6) (by decide +kernel)
    (inst216 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1.output 1176 rfl
  let u2 := regStep l.actualEntry 216 u1 6 (a.b.output+1176)
  change At (a := a) l u2 220 at p2
  have h2 := h1.regNext p2 (by decide)
  have v2 : HasWord u2 6 (a.b.output+1176) := word_set (validReg _ (by decide)) _
  have dst2 : HasWord u2 22 (longCursor a.b) := dst1.regKeep (by decide)
  have sp2 : HasWord u2 24 a.b.sprec := sp1.regKeep (by decide)
  have n2 : HasWord u2 11 (BitVec.ofNat 64 (retryCount a.b)) := n1.regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_sub e p2 (lhs := 6) (rhs := 22) (dst := 6) (by decide +kernel)
    (inst220 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v2 dst2 rfl
  rw [longCursor,g.remaining] at r2 p3
  let u3 := regStep l.actualEntry 220 u2 6 (BitVec.ofNat 64 (retryBudget a.b))
  change At (a := a) l u3 224 at p3
  have h3 := h2.regNext p3 (by decide)
  have v3 : HasWord u3 6 (BitVec.ofNat 64 (retryBudget a.b)) := word_set (validReg _ (by decide)) _
  have dst3 : HasWord u3 22 (longCursor a.b) := dst2.regKeep (by decide)
  have sp3 : HasWord u3 24 a.b.sprec := sp2.regKeep (by decide)
  have n3 : HasWord u3 11 (BitVec.ofNat 64 (retryCount a.b)) := n2.regKeep (by decide)
  have left : HasWord u3 10 (longCursor a.b) := (v1.regKeep (by decide)).regKeep (by decide)
  have cut := one_bltu e p3 (target := 486) (lhs := 6) (rhs := 11) (by decide +kernel)
    (inst224 u3 (e.controls _ p3.frame).2.2) 262 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) v3 n3 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [budgetLog,e.located.entry]
  by_cases large : retryBudget a.b < retryCount a.b
  · simp only [decide_eq_true_eq,if_pos (e.fields.tooLarge.mpr large)] at cut
    rw [if_pos large]
    exact ⟨_,(r0.append (r1.append (r2.append cut.1))).path,
      ⟨h3.jumpNext cut.2,sp3.jump,c.placed,dst3.jump⟩,n3.jump,left.jump⟩
  · simp only [decide_eq_true_eq,if_neg (mt e.fields.tooLarge.mp large)] at cut
    rw [if_neg large]
    exact ⟨_,(r0.append (r1.append (r2.append cut.1))).path,
      ⟨h3.skipNext cut.2,sp3.skip,c.placed,dst3.skip⟩,n3.skip,left.skip⟩

end Quic.PacketBuild.RISCV64
