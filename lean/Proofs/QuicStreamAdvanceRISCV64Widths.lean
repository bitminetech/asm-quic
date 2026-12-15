import Proofs.QuicStreamAdvanceAccess
import Proofs.QuicStreamAdvanceRISCV64Unique
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


open Quic.RangesRemove.RISCV64 (data)

theorem fetchAndWidth {ctx : R.RunContext} (fixed : ctx.base = Remove.linkedEntry .linuxRV)
    {es : List Quic.RangesRemove.RISCV64.Event} {t : RAMMachine}
    (tr : R.Traced ctx es s t)
    {event : Quic.RangesRemove.RISCV64.Event} (member : event ∈ es) :
    (∃ i, event.pc = ctx.base + BitVec.ofNat 64 i ∧
      0 < removeWidth ctx.base event.pc ∧ i + removeWidth ctx.base event.pc ≤ 68) ∧
    positive (data event) := by
  induction tr with
  | nil => simp at member
  | @next s t u i ev es site pc seen step _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    case inr => exact ih h
    rw [← seen]
    constructor
    · refine ⟨i,rfl,?_⟩
      change 0 < removeWidth ctx.base (ctx.base + BitVec.ofNat 64 i) ∧
        i + removeWidth ctx.base (ctx.base + BitVec.ofNat 64 i) ≤ 68
      by_cases endAt : i = 66
      · subst i; rw [fixed]; decide +kernel
      · have h := (show ∀ j ∈ Quic.RangesRemove.RISCV64.sites, j ≤ 64 ∨ j = 66 by decide +kernel) i site
        unfold removeWidth
        split <;> omega
    · simp only [data,Quic.RangesRemove.RISCV64.observe,Quic.RangesRemove.RISCV64.event]
      split <;> solve
        | trivial
        | (cases s.regs.get? .x10 <;> simp [positive])
        | (cases s.regs.get? .x11 <;> simp [positive])
        | (cases s.regs.get? .x17 <;> simp [positive])

end Quic.StreamAdvance.RISCV64
