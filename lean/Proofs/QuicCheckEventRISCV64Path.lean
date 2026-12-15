import Expected.QuicCheckEventRISCV64
import Proofs.QuicCheckEventRISCV64Decode
import Proofs.QuicCheckEventBaseline
import Proofs.QuicLookupBounds
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.CheckEvent.RVBody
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

theorem codeWidth (c : Call) : (c.g.d.a.code .linuxRV).size = 228 := by rfl

theorem calleeWidth (c : Call) : (c.g.d.a.callee .linuxRV).size = 40 := by rfl

theorem avoid (c : Call) {v : Address} (inside : (c.g.d.a.code .linuxRV).Contains v) :
    v ≠ c.g.d.a.entry - 48 := by
  intro eq
  have lo : c.g.d.a.entry.toNat ≤ v.toNat := inside.1
  rw [eq,BitVec.toNat_sub] at lo
  have := c.g.d.placed
  rw [show (48 : Address).toNat = 48 from rfl] at lo
  omega

theorem calleeRet (c : Call) : c.g.d.a.entry - 48 ≠ c.g.d.a.ret := by
  have mem : (c.g.d.a.callee .linuxRV).Contains (c.g.d.a.entry-48) := by
    refine ⟨Nat.le_refl _,?_⟩
    rw [calleeWidth]
    change (c.g.d.a.entry-48).toNat < (c.g.d.a.entry-48).toNat + 40
    omega
  exact fun eq => c.g.d.ret _ (by simp) (eq ▸ mem)

theorem progress (h : Route c s es t) :
    Prefix (advance c.g.d.a.entry) (fun q => q.regs.get? .PC = some c.g.d.a.ret) s t := by
  induction h with
  | done => exact .done _
  | append _ _ x y => exact x.trans y
  | @one s t i off pc ran _ _ =>
    have lt : i < 228 := by
      have h : (Linked.offsets .linuxRV).all (· < 228) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp h i off)
    have inside : (c.g.d.a.code .linuxRV).Contains (atByte c.g.d.a.entry i) :=
      member (r := c.g.d.a.code .linuxRV) (i := i)
        (c.g.d.text _ (by simp)).1 (by rw [codeWidth]; exact lt)
    refine .next ?_ ?_ (.done _)
    · intro eq
      exact c.g.d.ret _ (by simp) ((Option.some.inj (pc.symm.trans eq)) ▸ inside)
    · simp only [advance,pc,Option.some.injEq,avoid c inside,if_false,ran]
  | @nested s t l es site entry map phys steps _ =>
    have base : l.actualEntry = c.g.d.a.entry-48 := by
      rcases site with h|h
      · rw [h]; exact c.g.d.datagram.callee
      · rw [h]; exact c.g.d.dial.callee
    have pc : s.machine.regs.get? .PC = some (c.g.d.a.entry-48) := by
      rw [entry.initial,s.context.pc,entry.atEntry,base]
    refine .next ?_ ?_ (.done _)
    · intro eq
      exact calleeRet c (Option.some.inj (pc.symm.trans eq))
    · simp only [advance,pc,if_true,steps.2.1]

end Quic.CheckEvent.RVBody
