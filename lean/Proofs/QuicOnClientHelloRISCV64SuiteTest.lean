import Proofs.QuicOnClientHelloRISCV64SuiteLoopSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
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

def loopTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 224,fetchWidth (address b.entry 224) 224,[]⟩]

theorem loopTestScope (e : Loaded l a) : Scoped .linuxRV a.b (loopTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 224)
    (by change 224 + _ ≤ 1482;have := (fw 224).2;omega) (fw 224).1 noAccess) ?_
  exact .empty

variable {cur last mask : Address} {xs ys : Wire}

theorem testSuite (e : Loaded l a) (c : Children RAMMachine)
    (h : SuiteAt l a s cur last xs ys mask 224) :
    ∃ t, Route engine .linuxRV a.b c ((loopTestLog a.b).map Observation.step) s t ∧
      SuiteAt l a t cur last xs ys mask (if xs = [] then 300 else 228) := by
  have f := h.exit
  have p0 := f.pc
  have cmp := one_branch e p0 (lhs := 10) (rhs := 23) (target := 300)
    (by decide +kernel) (inst224 s (e.controls _ p0.frame).2.2) .ge 76 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.cursor h.savedEnd rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 224) 224 s] =
      loopTestLog a.b := by rw [← e.located.entry];rfl
  have path := cmp.1.path
  rw [events] at path
  have run := Route.block (c := c) path (loopTestScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,h.window.done] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,f.sp.jump,f.bank⟩,h.outside,h.window,
      h.conn.jump,h.limit.jump,h.work.jump,h.tls.jump,h.base.jump,h.key.jump,h.group.jump,
      h.flags.jump,h.cursor.jump,h.bound.jump,h.savedEnd.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,f.sp.skip,f.bank⟩,h.outside,h.window,
      h.conn.skip,h.limit.skip,h.work.skip,h.tls.skip,h.base.skip,h.key.skip,h.group.skip,
      h.flags.skip,h.cursor.skip,h.bound.skip,h.savedEnd.skip⟩

end Quic.OnClientHello.RISCV64
