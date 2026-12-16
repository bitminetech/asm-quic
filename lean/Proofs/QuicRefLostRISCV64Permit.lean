import Proofs.QuicRefLostRISCV64Accept
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {z : LossLink d}


open Quic.StreamLoss.RVBody (scratch Guest stable)

theorem loss_stable {g : Guest} (base : CallFrame a g.s) (same : g.footprint = a.footprint)
    (t : RAMMachine) (u : stable g t) : lossStable a t := by
  constructor
  · intro r x y
    have nv : ¬ volatileReg r := by
      intro bad
      simp only [volatileReg,List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (apply x; unfold scratch; decide) | (apply y; decide)
    exact (base.1 _ nv).trans (u.1 _ x y)
  · exact fun i hi => (base.2 i hi).trans (u.2 i (same.symm ▸ hi))
  · exact base.retains.trans u.retains

theorem StreamStart.loss_regs (h : StreamStart a s) (e : Loaded l a) :
    ∀ r ∈ StreamLoss.RVBody.saved, (s.regs.get? r).isSome := by
  intro r hr
  simp only [StreamLoss.RVBody.saved,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show s.regs.get? .x1 = some _ from h.link];rfl
  · rw [show s.regs.get? .x2 = some _ from h.sp];rfl
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · rw [← h.fixed.1 .x25 (by unfold volatileReg; decide)];exact e.registers _ (by decide)
  · rw [← h.fixed.1 .x26 (by unfold volatileReg; decide)];exact e.registers _ (by decide)
  · rw [← h.fixed.1 .x27 (by unfold volatileReg; decide)];exact e.registers _ (by decide)

end Quic.RefLost.RISCV64
