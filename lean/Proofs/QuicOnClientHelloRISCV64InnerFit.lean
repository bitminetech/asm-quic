import Proofs.QuicOnClientHelloRISCV64InnerFitSites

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

structure Checked (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt l a s off q mark
  input : Window a.b (bytes a s) cur last xs ys
  next : HasWord s 10 cur
  limit : HasWord s 19 last
  endPtr : HasWord s 23 last

def versionsFitLog (b : Buffers) : List Event :=
  [⟨address b.entry 678,fetchWidth (address b.entry 678) 678,[]⟩,
   ⟨address b.entry 682,fetchWidth (address b.entry 682) 682,[]⟩]

theorem versionsFitScope (e : Loaded l a) : Scoped .linuxRV a.b (versionsFitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 678)
    (by change 678 + _ ≤ 1482;have := (fw 678).2;omega) (fw 678).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 682)
    (by change 682 + _ ≤ 1482;have := (fw 682).2;omega) (fw 682).1 noAccess) ?_
  exact .empty

theorem versionsFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children RAMMachine)
    (h : ValueAt l a s 678 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((versionsFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked l a t 686 cur last xs ys q mark
       else ScanAt l a t 1412 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 10) (rhs := 11) (dst := 23) (by decide +kernel)
    (inst678 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) _ _ h.next h.value rfl
  let u := regStep l.actualEntry 678 s 23 (cur + BitVec.ofNat 64 n)
  change At (a := a) l u 682 at p1
  have ready : ScanAt l a u 682 q mark := g.afterReg p1 (by decide)
  have guess : HasWord u 23 (cur + BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have limit : HasWord u 19 last := h.limit.regKeep (by decide)
  have next : HasWord u 10 cur := h.next.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 23) (rhs := 19) (target := 1412)
    (by decide +kernel) (inst682 u (e.controls _ p1.frame).2.2) .ne 730 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) guess limit rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 678) 678 s,observe (address l.actualEntry 682) 682 u] =
      versionsFitLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (versionsFitScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases exactSize : n = xs.length
  · simp only [if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at cmp run ⊢
    have saved : HasWord u 23 last := by rw [← eq.mpr exactSize];exact guess
    exact ⟨_,run,ready.skip cmp.2,h.input,next.skip,limit.skip,saved.skip⟩
  · simp only [if_neg exactSize,if_pos exactSize] at cmp run ⊢
    exact ⟨_,run,ready.jump cmp.2⟩

def groupsFitLog (b : Buffers) : List Event :=
  [⟨address b.entry 816,fetchWidth (address b.entry 816) 816,[]⟩,
   ⟨address b.entry 820,fetchWidth (address b.entry 820) 820,[]⟩]

theorem groupsFitScope (e : Loaded l a) : Scoped .linuxRV a.b (groupsFitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 816)
    (by change 816 + _ ≤ 1482;have := (fw 816).2;omega) (fw 816).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by change 820 + _ ≤ 1482;have := (fw 820).2;omega) (fw 820).1 noAccess) ?_
  exact .empty

theorem groupsFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children RAMMachine)
    (h : ValueAt l a s 816 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((groupsFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked l a t 824 cur last xs ys q mark
       else ScanAt l a t 1412 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 10) (rhs := 11) (dst := 23) (by decide +kernel)
    (inst816 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) _ _ h.next h.value rfl
  let u := regStep l.actualEntry 816 s 23 (cur + BitVec.ofNat 64 n)
  change At (a := a) l u 820 at p1
  have ready : ScanAt l a u 820 q mark := g.afterReg p1 (by decide)
  have guess : HasWord u 23 (cur + BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have limit : HasWord u 19 last := h.limit.regKeep (by decide)
  have next : HasWord u 10 cur := h.next.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 23) (rhs := 19) (target := 1412)
    (by decide +kernel) (inst820 u (e.controls _ p1.frame).2.2) .ne 592 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) guess limit rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 816) 816 s,observe (address l.actualEntry 820) 820 u] =
      groupsFitLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (groupsFitScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases exactSize : n = xs.length
  · simp only [if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at cmp run ⊢
    have saved : HasWord u 23 last := by rw [← eq.mpr exactSize];exact guess
    exact ⟨_,run,ready.skip cmp.2,h.input,next.skip,limit.skip,saved.skip⟩
  · simp only [if_neg exactSize,if_pos exactSize] at cmp run ⊢
    exact ⟨_,run,ready.jump cmp.2⟩

def sharesFitLog (b : Buffers) : List Event :=
  [⟨address b.entry 962,fetchWidth (address b.entry 962) 962,[]⟩,
   ⟨address b.entry 966,fetchWidth (address b.entry 966) 966,[]⟩]

theorem sharesFitScope (e : Loaded l a) : Scoped .linuxRV a.b (sharesFitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 962)
    (by change 962 + _ ≤ 1482;have := (fw 962).2;omega) (fw 962).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 966)
    (by change 966 + _ ≤ 1482;have := (fw 966).2;omega) (fw 966).1 noAccess) ?_
  exact .empty

theorem sharesFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children RAMMachine)
    (h : ValueAt l a s 962 cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((sharesFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked l a t 970 cur last xs ys q mark
       else ScanAt l a t 1412 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 10) (rhs := 11) (dst := 23) (by decide +kernel)
    (inst962 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) _ _ h.next h.value rfl
  let u := regStep l.actualEntry 962 s 23 (cur + BitVec.ofNat 64 n)
  change At (a := a) l u 966 at p1
  have ready : ScanAt l a u 966 q mark := g.afterReg p1 (by decide)
  have guess : HasWord u 23 (cur + BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have limit : HasWord u 19 last := h.limit.regKeep (by decide)
  have next : HasWord u 10 cur := h.next.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 23) (rhs := 19) (target := 1412)
    (by decide +kernel) (inst966 u (e.controls _ p1.frame).2.2) .ne 446 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) guess limit rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 962) 962 s,observe (address l.actualEntry 966) 966 u] =
      sharesFitLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (sharesFitScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases exactSize : n = xs.length
  · simp only [if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at cmp run ⊢
    have saved : HasWord u 23 last := by rw [← eq.mpr exactSize];exact guess
    exact ⟨_,run,ready.skip cmp.2,h.input,next.skip,limit.skip,saved.skip⟩
  · simp only [if_neg exactSize,if_pos exactSize] at cmp run ⊢
    exact ⟨_,run,ready.jump cmp.2⟩

end Quic.OnClientHello.RISCV64.Inner
