import Proofs.QuicOnClientHelloRISCV64InnerMaskSites

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def versionCompareLog (b : Buffers) : List Event :=
  [⟨address b.entry 746,fetchWidth (address b.entry 746) 746,[]⟩,
   ⟨address b.entry 750,fetchWidth (address b.entry 750) 750,[]⟩]

theorem versionCompareScope (e : Loaded l a) : Scoped .linuxRV a.b (versionCompareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 746)
    (by change 746 + _ ≤ 1482;have := (fw 746).2;omega) (fw 746).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 750)
    (by change 750 + _ ≤ 1482;have := (fw 750).2;omega) (fw 750).1 noAccess) ?_
  exact .empty

theorem versionCompare (e : Loaded l a) (c : Children RAMMachine)
    (h : ElementAt l a s 746 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((versionCompareLog a.b).map Observation.step) s t ∧
      ElementAt l a t (if n = 772 then 754 else 686) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = (772 : Address) ↔ n = 772 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 5) (by decide +kernel)
    (inst746 s (e.controls _ p0.frame).2.2) (validReg _ (by decide)) 772
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 746 s 5 772
  change At (a := a) l u 750 at p1
  have ref : HasWord u 5 772 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 11) (rhs := 5) (target := 686)
    (by decide +kernel) (inst750 u (e.controls _ p1.frame).2.2) .ne (-64) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 746) 746 s,observe (address l.actualEntry 750) 750 u] =
      versionCompareLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (versionCompareScope e)
  have gu : ScanAt l a u 750 q mark := g.afterReg p1 (by decide)
  have w10 : HasWord u 10 cur := h.val.next.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 n) := value.regKeep (by decide)
  have w19 : HasWord u 19 last := h.val.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := h.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = 772
  · simp only [if_pos same,if_neg (show ¬ n ≠ 772 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,h.val.input,w10.skip,w11.skip,bound,w19.skip⟩,w23.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,h.val.input,w10.jump,w11.jump,bound,w19.jump⟩,w23.jump⟩

def firstGroupCompareLog (b : Buffers) : List Event :=
  [⟨address b.entry 884,fetchWidth (address b.entry 884) 884,[]⟩,
   ⟨address b.entry 886,fetchWidth (address b.entry 886) 886,[]⟩]

theorem firstGroupCompareScope (e : Loaded l a) : Scoped .linuxRV a.b (firstGroupCompareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 884)
    (by change 884 + _ ≤ 1482;have := (fw 884).2;omega) (fw 884).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 886)
    (by change 886 + _ ≤ 1482;have := (fw 886).2;omega) (fw 886).1 noAccess) ?_
  exact .empty

theorem firstGroupCompare (e : Loaded l a) (c : Children RAMMachine)
    (h : ElementAt l a s 884 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((firstGroupCompareLog a.b).map Observation.step) s t ∧
      ElementAt l a t (if n = 29 then 890 else 894) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = (29 : Address) ↔ n = 29 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 5) (by decide +kernel)
    (inst884 s (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 29
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 884 s 5 29
  change At (a := a) l u 886 at p1
  have ref : HasWord u 5 29 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 11) (rhs := 5) (target := 894)
    (by decide +kernel) (inst886 u (e.controls _ p1.frame).2.2) .ne (8) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 884) 884 s,observe (address l.actualEntry 886) 886 u] =
      firstGroupCompareLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (firstGroupCompareScope e)
  have gu : ScanAt l a u 886 q mark := g.afterReg p1 (by decide)
  have w10 : HasWord u 10 cur := h.val.next.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 n) := value.regKeep (by decide)
  have w19 : HasWord u 19 last := h.val.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := h.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = 29
  · simp only [if_pos same,if_neg (show ¬ n ≠ 29 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,h.val.input,w10.skip,w11.skip,bound,w19.skip⟩,w23.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,h.val.input,w10.jump,w11.jump,bound,w19.jump⟩,w23.jump⟩

def secondGroupCompareLog (b : Buffers) : List Event :=
  [⟨address b.entry 894,fetchWidth (address b.entry 894) 894,[]⟩,
   ⟨address b.entry 896,fetchWidth (address b.entry 896) 896,[]⟩]

theorem secondGroupCompareScope (e : Loaded l a) : Scoped .linuxRV a.b (secondGroupCompareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 894)
    (by change 894 + _ ≤ 1482;have := (fw 894).2;omega) (fw 894).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 896)
    (by change 896 + _ ≤ 1482;have := (fw 896).2;omega) (fw 896).1 noAccess) ?_
  exact .empty

theorem secondGroupCompare (e : Loaded l a) (c : Children RAMMachine)
    (h : ElementAt l a s 894 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((secondGroupCompareLog a.b).map Observation.step) s t ∧
      ElementAt l a t (if n = 23 then 900 else 824) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = (23 : Address) ↔ n = 23 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 5) (by decide +kernel)
    (inst894 s (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 23
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 894 s 5 23
  change At (a := a) l u 896 at p1
  have ref : HasWord u 5 23 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 11) (rhs := 5) (target := 824)
    (by decide +kernel) (inst896 u (e.controls _ p1.frame).2.2) .ne (-72) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 894) 894 s,observe (address l.actualEntry 896) 896 u] =
      secondGroupCompareLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (secondGroupCompareScope e)
  have gu : ScanAt l a u 896 q mark := g.afterReg p1 (by decide)
  have w10 : HasWord u 10 cur := h.val.next.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 n) := value.regKeep (by decide)
  have w19 : HasWord u 19 last := h.val.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := h.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = 23
  · simp only [if_pos same,if_neg (show ¬ n ≠ 23 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,h.val.input,w10.skip,w11.skip,bound,w19.skip⟩,w23.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,h.val.input,w10.jump,w11.jump,bound,w19.jump⟩,w23.jump⟩

end Quic.OnClientHello.RISCV64.Inner
