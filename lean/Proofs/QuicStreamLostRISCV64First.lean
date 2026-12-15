import Expected.QuicStreamLostRISCV64
import Proofs.QuicStreamLostRISCV64Decode
import Proofs.QuicStreamLostMemory
import Proofs.QuicStreamLostRISCV64Decode
import Proofs.QuicHeapAllocRegion

noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

theorem callerSite : Quic.StreamLost.Linked.rvOffsets.all (fun i => decide (i < 134)) = true := by decide +kernel

private theorem bindSome {α β : Type} (a : α) (f : α → Option β) :
    (some a >>= f) = f a := rfl

abbrev Until (c : Call) := Prefix (advance c.g.d.b) (fun s => s.regs.get? .PC = some c.g.d.b.ret)

theorem codeSize (c : Call) : c.g.d.b.code .linuxRV = ⟨c.g.d.b.entry,136⟩ := by rfl
theorem contains {r : Region} {i : Nat} (valid : r.Valid) (fit : i < r.size) :
    r.Contains (Offset r.base i) :=
  HeapAlloc.Registered.offset_in valid (a := r.base) (w := r.size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ fit

theorem inCode {r : Region} {a : Address} :
    member r.base r.size a = true ↔ r.Contains a := decide_eq_true_iff

open Quic.CrxTouches.Registered (Obs Chain)

theorem childPath (c : Call) {es : List Obs}
    (run : Chain (RangesAdd.RISCV64.transition c.g.d.childLoad) s es t)
    (fetches : ∀ o ∈ es, (c.g.d.b.callee .linuxRV).Contains o.fetch.address) :
    Until c s t := by
  induction run with
  | nil => exact .done _
  | @next s u t o es step _ ih =>
    have hit := fetches o (by simp)
    have rest := ih (fun e he => fetches e (List.mem_cons_of_mem _ he))
    obtain ⟨off,site,width,ins,_,pc,_,_,executed⟩ := step
    let v := RangesAdd.RISCV64.atOffset c.g.d.childLoad.actualEntry off
    have body : RangesAdd.RISCV64.offsets.all (fun i => decide (i < 248)) = true := by decide +kernel
    have inside : (c.g.d.b.callee .linuxRV).Contains v := by
      unfold v RangesAdd.RISCV64.atOffset
      rw [c.g.d.loaded.target]
      exact contains (r := c.g.d.b.callee .linuxRV) (c.g.d.valid.loaded _ (by simp)).1
        (of_decide_eq_true (List.all_eq_true.mp body _ site))
    have no : member c.g.d.b.entry 134 v ≠ true := by
      intro yes
      apply c.g.d.valid.distinct v _ inside
      rw [codeSize]
      simp only [member,decide_eq_true_eq] at yes
      change c.g.d.b.entry.toNat ≤ v.toNat ∧ v.toNat < c.g.d.b.entry.toNat+136
      omega
    have yes : member c.g.d.b.target 248 v = true :=
      (inCode (r := c.g.d.b.callee .linuxRV)).mpr inside
    change s.regs.get? .PC = some v at pc
    refine .next (fun eq => c.g.d.valid.returnPC.2 ((Option.some.inj (pc.symm.trans eq)) ▸ inside)) ?_ rest
    simp only [advance,pc,bindSome,selectRetire,if_neg no,yes,if_true,executed]

theorem Route.first {es} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s t off site pc executed _ =>
    have valid := (c.g.d.valid.loaded (c.g.d.b.code .linuxRV) (by simp)).1
    have hit : (c.g.d.b.code .linuxRV).Contains (Offset c.g.d.b.entry off) :=
      contains valid (by rw [codeSize];exact Nat.lt_trans (of_decide_eq_true (List.all_eq_true.mp callerSite _ site)) (by decide : 134 < 136))
    have yes : member c.g.d.b.entry 134 (Offset c.g.d.b.entry off) = true := by
      apply inCode (r := ⟨c.g.d.b.entry,134⟩) |>.mpr
      rw [codeSize] at valid
      exact contains (r := ⟨c.g.d.b.entry,134⟩) (by unfold Region.Valid at *; simp at valid ⊢; omega)
        (of_decide_eq_true (List.all_eq_true.mp callerSite _ site))
    refine .next (fun eq => c.g.d.valid.returnPC.1 ((Option.some.inj (pc.symm.trans eq)) ▸ hit)) ?_ (.done _)
    simp only [advance,pc,bindSome,selectRetire,yes,if_true,executed]
  | add _ _ steps fetches _ => exact childPath c steps fetches
  | append _ _ ih jh => exact ih.trans jh

end Quic.StreamLoss.RVBody
