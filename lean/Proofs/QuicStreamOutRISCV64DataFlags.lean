import Proofs.QuicStreamOutRISCV64DataSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}

theorem resetMask (e : Loaded l a) (h : At (a := a) l s 644) (has : HasWord s 31 1) :
    Runs a [observe (address l.actualEntry 644) 644 s] s
        (regStep l.actualEntry 644 s 31 2048) ∧
      At (a := a) l (regStep l.actualEntry 644 s 31 2048) 646 := by
  apply one_reg e h (by decide +kernel) (inst644 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (.C_SLLI (11,r 31))) =
      .SHIFTIOP (11,r 31,r 31,.SLLI) := rfl
  rw [enc]
  have read := stage_reads l.actualEntry 644 31 _ (.inr (validReg _ (by decide))) has
  change (rX_bits (r 31)).run _ = _ at read
  simp only [execute_SHIFTIOP,run_bind,read,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

def resetFlagLog (b : Buffers) : List Event :=
  [⟨address b.entry 638,fetchWidth (address b.entry 638) 638,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 642,fetchWidth (address b.entry 642) 642,[]⟩,
   ⟨address b.entry 644,fetchWidth (address b.entry 644) 644,[]⟩,
   ⟨address b.entry 646,fetchWidth (address b.entry 646) 646,[]⟩,
   ⟨address b.entry 650,fetchWidth (address b.entry 650) 650,[]⟩]

theorem resetFlagScope (e : Loaded l a) : Scoped .linuxRV a.b (resetFlagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 638)
    (by change 638 + _ ≤ 1040;have := (fw 638).2;omega) (fw 638).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 642)
    (by change 642 + _ ≤ 1040;have := (fw 642).2;omega) (fw 642).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 644)
    (by change 644 + _ ≤ 1040;have := (fw 644).2;omega) (fw 644).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 646)
    (by change 646 + _ ≤ 1040;have := (fw 646).2;omega) (fw 646).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 650)
    (by change 650 + _ ≤ 1040;have := (fw 650).2;omega) (fw 650).1 noAccess) ?_
  exact .empty

theorem resetFlag (e : Loaded l a) (h : Active l a s 638 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (resetFlagLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 2048 ≠ 0 then 998 else 654) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,e.geometry.flagRange.2,.inl e.geometry.flagRange.1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst638 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 638 s 5 (flags)
  change At (a := a) l u1 642 at p1
  have a1 : Active l a u1 642 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 31) (by decide +kernel)
    (inst642 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u2 := regStep l.actualEntry 642 u1 31 1
  change At (a := a) l u2 644 at p2
  have a2 : Active l a u2 644 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 31 1 := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := resetMask e p2 val2
  let u3 := regStep l.actualEntry 644 u2 31 (2048)
  change At (a := a) l u3 646 at p3
  have a3 : Active l a u3 646 n := a2.regNext p3 (by decide)
  have val3 : HasWord u3 31 (2048) := word_set (validReg _ (by decide)) _
  have left : HasWord u3 5 flags := (show HasWord u2 5 flags from val1.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_and e p3 (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
    (inst646 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ left val3 rfl
  let u4 := regStep l.actualEntry 646 u3 5 (flags &&& 2048)
  change At (a := a) l u4 650 at p4
  have a4 : Active l a u4 650 n := a3.regNext p4 (by decide)
  have val4 : HasWord u4 5 (flags &&& 2048) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p4 (lhs := 5) (rhs := 0) (target := 998) (by decide +kernel)
    (inst650 u4 (e.controls _ p4.frame).2.2) .ne 348 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val4 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 638,fetchWidth (address l.actualEntry 638) 638,[(.read,a.b.stream+48,8)]⟩,
       ⟨address l.actualEntry 642,fetchWidth (address l.actualEntry 642) 642,[]⟩,
       ⟨address l.actualEntry 644,fetchWidth (address l.actualEntry 644) 644,[]⟩,
       ⟨address l.actualEntry 646,fetchWidth (address l.actualEntry 646) 646,[]⟩] s u4 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 638,fetchWidth (address l.actualEntry 638) 638,
      [(.read,reg s .x18+48,8)]⟩] s u1 at first
    have base : reg s .x18 = a.b.stream := by
      have start : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path.append (r2.path.append (r3.path)))
  have test : Condition.ne.holds (flags &&& 2048) 0 =
      decide (flags &&& 2048 ≠ 0) := by rfl
  simp only [test] at branch
  rw [resetFlagLog,e.located.entry]
  by_cases take : flags &&& 2048 ≠ 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a4.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a4.skipNext branch.2⟩

def retryFlagLog (b : Buffers) : List Event :=
  [⟨address b.entry 726,fetchWidth (address b.entry 726) 726,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 730,fetchWidth (address b.entry 730) 730,[]⟩,
   ⟨address b.entry 734,fetchWidth (address b.entry 734) 734,[]⟩]

theorem retryFlagScope (e : Loaded l a) : Scoped .linuxRV a.b (retryFlagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 726)
    (by change 726 + _ ≤ 1040;have := (fw 726).2;omega) (fw 726).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 730)
    (by change 730 + _ ≤ 1040;have := (fw 730).2;omega) (fw 730).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 734)
    (by change 734 + _ ≤ 1040;have := (fw 734).2;omega) (fw 734).1 noAccess) ?_
  exact .empty

theorem retryFlag (e : Loaded l a) (h : Active l a s 726 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (retryFlagLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 128 = 0 then 772 else 738) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,e.geometry.flagRange.2,.inl e.geometry.flagRange.1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst726 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 726 s 5 (flags)
  change At (a := a) l u1 730 at p1
  have a1 : Active l a u1 730 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst730 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 128 rfl
  let u2 := regStep l.actualEntry 730 u1 5 (flags &&& 128)
  change At (a := a) l u2 734 at p2
  have a2 : Active l a u2 734 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 128) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 772) (by decide +kernel)
    (inst734 u2 (e.controls _ p2.frame).2.2) .eq 38 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 726,fetchWidth (address l.actualEntry 726) 726,[(.read,a.b.stream+48,8)]⟩,
       ⟨address l.actualEntry 730,fetchWidth (address l.actualEntry 730) 730,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 726,fetchWidth (address l.actualEntry 726) 726,
      [(.read,reg s .x18+48,8)]⟩] s u1 at first
    have base : reg s .x18 = a.b.stream := by
      have start : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 128) 0 =
      decide (flags &&& 128 = 0) := by rfl
  simp only [test] at branch
  rw [retryFlagLog,e.located.entry]
  by_cases take : flags &&& 128 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

end Quic.StreamOut.RISCV64
