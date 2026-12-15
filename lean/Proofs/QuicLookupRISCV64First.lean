import Expected.QuicLookupRISCV64
import Proofs.QuicLookupBounds
import Proofs.QuicSlotRVBaseline

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
variable {k : TableKind} {s t u : RAMMachine} {es : List Obs}

abbrev Until (c : Call k) := Prefix (advance k c.g.d.b) (fun s => s.regs.get? .PC = some c.g.d.b.ret)

theorem runSome {α β : Type} (x : α) (f : α → Option β) : (some x >>= f) = f x := rfl

theorem childPath (c : Call k) {m a} {path : List Nat}
    (run : Slot.RISCV64.Audited m a s path t)
    (fetches : ∀ o ∈ path.map (Slot.RISCV64.event m a), (c.g.d.b.callee .linuxRV).Contains o.1) :
    Until c s t := by
  induction run with
  | done => exact .done _
  | @next s u t i rest pc _ step _ ih =>
    let v := Slot.RISCV64.sitePC a.base i
    have inside : (c.g.d.b.callee .linuxRV).Contains v :=
      fetches (Slot.RISCV64.event m a i) (by simp)
    have out : ¬ (c.g.d.b.entry.toNat ≤ v.toNat ∧
        v.toNat < c.g.d.b.entry.toNat+(Linked.image .linuxRV k).length) := by
      intro bad
      exact c.g.d.valid.distinct v (c.g.d.imageIn.sub bad) inside
    have yes : c.g.d.b.target.toNat ≤ v.toNat ∧ v.toNat < c.g.d.b.target.toNat+64 := inside
    change s.regs.get? .PC = some v at pc
    refine .next (fun eq => c.g.d.valid.ret.2 ((Option.some.inj (pc.symm.trans eq)) ▸ inside)) ?_
      (ih fun o ho => fetches o (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ ho))
    simp only [advance,pc,runSome,if_neg out,if_pos yes,step]

theorem Route.first {c : Call k} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s t i off pc step _ _ =>
    have bounds : (Linked.offsets .linuxRV k).all
        (fun j => decide (j < (Linked.image .linuxRV k).length)) = true := by cases k <;> decide +kernel
    have hit := member c.g.d.imageIn.1 (i := i) (of_decide_eq_true (List.all_eq_true.mp bounds i off))
    let v := atByte c.g.d.b.entry i
    have inBody : c.g.d.b.entry.toNat ≤ v.toNat ∧
        v.toNat < c.g.d.b.entry.toNat + (Linked.image .linuxRV k).length := hit
    have inside : (c.g.d.b.code .linuxRV k).Contains v := c.g.d.imageIn.sub hit
    change s.regs.get? .PC = some v at pc
    refine .next (fun eq => c.g.d.valid.ret.1 ((Option.some.inj (pc.symm.trans eq)) ▸ inside)) ?_ (.done _)
    simp only [advance,pc,runSome,if_pos inBody,step]
  | slot _ _ run audit fetches =>
    apply childPath c audit.2.1
    rw [run.2] at fetches
    exact fetches
  | append _ _ left right => exact left.trans right

end Quic.Lookup.RVBody
