import Proofs.QuicOnClientHelloRISCV64InnerTestSites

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

open Quic.OnEE (word_read)

variable {cur last mark : Address} {xs ys : Wire} {q : Offers}

def versionsTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 686,fetchWidth (address b.entry 686) 686,[]⟩]

theorem versionsTestScope (e : Loaded l a) : Scoped .linuxRV a.b (versionsTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 686)
    (by change 686 + _ ≤ 1482;have := (fw 686).2;omega) (fw 686).1 noAccess) ?_
  exact .empty

theorem versionsTest (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s 686 cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((versionsTestLog a.b).map Observation.step) s t ∧
      EntriesAt l a t (if xs = [] then 458 else 690) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have cmp := one_branch e p0 (lhs := 10) (rhs := 23) (target := 458)
    (by decide +kernel) (inst686 s (e.controls _ p0.frame).2.2) .ge (-228) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.next h.endPtr rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 686) 686 s] =
      versionsTestLog a.b := by rw [← e.located.entry];rfl
  have path := cmp.1.path
  rw [events] at path
  have run := Route.block (c := c) path (versionsTestScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,h.input.done] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,g.jump cmp.2,h.input,h.next.jump,h.limit.jump,h.endPtr.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,g.skip cmp.2,h.input,h.next.skip,h.limit.skip,h.endPtr.skip⟩

def groupsTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 824,fetchWidth (address b.entry 824) 824,[]⟩]

theorem groupsTestScope (e : Loaded l a) : Scoped .linuxRV a.b (groupsTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 824)
    (by change 824 + _ ≤ 1482;have := (fw 824).2;omega) (fw 824).1 noAccess) ?_
  exact .empty

theorem groupsTest (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s 824 cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((groupsTestLog a.b).map Observation.step) s t ∧
      EntriesAt l a t (if xs = [] then 458 else 828) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have cmp := one_branch e p0 (lhs := 10) (rhs := 23) (target := 458)
    (by decide +kernel) (inst824 s (e.controls _ p0.frame).2.2) .ge (-366) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.next h.endPtr rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 824) 824 s] =
      groupsTestLog a.b := by rw [← e.located.entry];rfl
  have path := cmp.1.path
  rw [events] at path
  have run := Route.block (c := c) path (groupsTestScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,h.input.done] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,g.jump cmp.2,h.input,h.next.jump,h.limit.jump,h.endPtr.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,g.skip cmp.2,h.input,h.next.skip,h.limit.skip,h.endPtr.skip⟩

def sharesTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 970,fetchWidth (address b.entry 970) 970,[]⟩]

theorem sharesTestScope (e : Loaded l a) : Scoped .linuxRV a.b (sharesTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 970)
    (by change 970 + _ ≤ 1482;have := (fw 970).2;omega) (fw 970).1 noAccess) ?_
  exact .empty

theorem sharesTest (e : Loaded l a) (c : Children RAMMachine)
    (h : EntriesAt l a s 970 cur last xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((sharesTestLog a.b).map Observation.step) s t ∧
      EntriesAt l a t (if xs = [] then 458 else 974) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have cmp := one_branch e p0 (lhs := 10) (rhs := 23) (target := 458)
    (by decide +kernel) (inst970 s (e.controls _ p0.frame).2.2) .ge (-512) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.next h.endPtr rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 970) 970 s] =
      sharesTestLog a.b := by rw [← e.located.entry];rfl
  have path := cmp.1.path
  rw [events] at path
  have run := Route.block (c := c) path (sharesTestScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,h.input.done] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,g.jump cmp.2,h.input,h.next.jump,h.limit.jump,h.endPtr.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,g.skip cmp.2,h.input,h.next.skip,h.limit.skip,h.endPtr.skip⟩

end Quic.OnClientHello.RISCV64.Inner
