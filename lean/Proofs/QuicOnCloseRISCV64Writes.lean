import Proofs.QuicOnCloseRISCV64Public
import Expected.QuicOnCloseRISCV64World
import Proofs.QuicOnCloseChanged

noncomputable section
namespace Quic.OnClose.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)

theorem linear (g : Installation c) (yes : c.g.d.active) {a : Address} (ok : Allows c.g.d a) :
    ∀ i < 8, c.g.physical (atByte a i) = atByte (c.g.physical a) i := by
  apply g.linear a _ (ok.ext c.grants.loans yes).1
  simpa [atByte] using ok.byte c.grants.loans yes 0 (by decide)

theorem unaliased (g : Installation c) (yes : c.g.d.active) {a : Address} (ok : Allows c.g.d a)
    (i : Nat) (hi : i < 8) (x : Address)
    (eq : c.g.physical (atByte a i) = c.g.physical x) : atByte a i = x := by
  apply g.aliases _ _ _ eq
  rcases ok.byte c.grants.loans yes i hi with slot|stack
  · exact .inr (.inl ((slotFit c.g.d yes.1).1.sub slot))
  · exact .inl (c.grants.loans.closeIn.sub stack)

def writes (g : Installation c) (yes : c.g.d.active) : Writes c.g.d RAMMachine where
  read m a := m.mem[(c.g.physical a).toNat]?
  patch m x := patchWord m (c.g.physical x.1) x.2
  writes m x ok i hi := by
    rw [linear c g yes ok i hi];exact patchWord_byte _ _ _ i hi
  other m x ok a sep := by
    apply patchWord_outside
    intro i hi eq
    apply sep i hi
    apply unaliased c g yes ok i hi
    rw [linear c g yes ok i hi]
    exact BitVec.eq_of_toNat_eq eq.symm

theorem deltaFrame (g : Installation c) (yes : c.g.d.active) (xs : List Store)
    (ok : ∀ x ∈ xs, Allows c.g.d x.1) (m : RAMMachine) (i : Nat)
    (out : ∀ v, Delta c.g.d v → i ≠ (c.g.physical v).toNat) :
    (xs.foldl (writes c g yes).patch m).mem[i]? = m.mem[i]? := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    refine (ih (fun _ hit => ok _ (List.mem_cons_of_mem _ hit)) _).trans ?_
    apply patchWord_outside
    intro j hj
    have hit := ok x (by simp)
    have no := out _ (hit.delta c.grants.loans j hj)
    rw [linear c g yes hit j hj] at no
    exact no

end Quic.OnClose.RVBody
