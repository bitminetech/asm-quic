import Proofs.QuicRangesAddRISCV64Store

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

structure SuccessRegisters (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (index count : Nat) (interval : Interval) : Prop where
  live : stable c s
  pc : s.regs.get? .PC = some (atOffset load.actualEntry 226)
  list : ScratchGPR.get s .a0 = some c.list
  start : ScratchGPR.get s .a1 = some interval.start
  stop : ScratchGPR.get s .a2 = some interval.stop
  countReg : ScratchGPR.get s .a3 = some (BitVec.ofNat 64 count)
  cursor : ScratchGPR.get s .a4 = some (slotPtr c index)

def successTrace (load : Load .linuxRV) (c : Invocation) (index : Nat) : List Obs :=
  [siteObs load 226 2 [⟨.write, slotPtr c index, 8⟩],
    siteObs load 228 2 [⟨.write, slotPtr c index+8#64, 8⟩],
    siteObs load 230 4 [⟨.write, c.list, 1⟩], siteObs load 234 2, siteObs load 236 2]

/-- Nonzero return values cannot be supplied by the missing-register default. -/
theorem status_present {t : RAMMachine} {v : Address} (eq : registered.status t = v) (nz : v ≠ 0) :
    (t.regs.get? .x10).isSome := by
  change (t.regs.get? .x10).getD 0 = v at eq
  cases hit : t.regs.get? .x10 with
  | none => rw [hit] at eq;exact (nz eq.symm).elim
  | some => rfl

private theorem count_byte (count : Nat) : UInt8.ofBitVec ((BitVec.ofNat 64 count).setWidth 8) =
    UInt8.ofNat count := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

set_option maxHeartbeats 1200000 in
theorem finish_success (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (valid : validRequest c) (index count : Nat) (interval : Interval)
    (known : SuccessRegisters load c s index count interval)
    (inside : index < (requestWord c 16).toNat) :
    let first := RangesRemove.slotAddress c.list.toNat index
    ∃ t, Chain (transition load) s (successTrace load c index) t ∧ registered.complete load c t ∧
      registered.abi load c t ∧ registered.status t = 0 ∧ (t.regs.get? .x10).isSome ∧
      bytes c t = fun q => if q = c.list.toNat then UInt8.ofNat count else
        writeWord (writeWord (bytes c s) first interval.start) (first+8) interval.stop q := by
  let offs := 8 + 16 * index
  have fit : offs + 16 ≤ listBytes (bytes c c.state) (layout load c) := by
    rw [capacity_size load c valid, RangesRemove.listSize]
    dsimp [offs]
    omega
  have aligned : offs % 8 = 0 := by dsimp [offs]; omega
  have alignedHi : (offs+8) % 8 = 0 := by omega
  let u := wordStoreState load c s 226 2 offs interval.start
  have step226 : transition load s (siteObs load 226 2 [⟨.write, slotPtr c index, 8⟩]) u :=
    store_word input known.live (by decide +kernel) known.pc 0 .a1 .a4 (slotPtr c index) interval.start
      offs rfl known.cursor known.start (BitVec.add_zero _) (by omega) aligned
  have uLive : stable c u := word_store_live input.1 known.live 226 2 offs _ (by omega)
  let v := wordStoreState load c u 228 2 (offs+8) interval.stop
  have step228 : transition load u (siteObs load 228 2 [⟨.write, slotPtr c index+8#64, 8⟩]) v := by
    have dest : slotPtr c index + (8 : Address) = c.list + BitVec.ofNat 64 (offs+8) := by
      change c.list + BitVec.ofNat 64 offs + BitVec.ofNat 64 8 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have fetched := store_word input uLive (by decide +kernel : 228 ∈ offsets)
      (word_store_pc load c s 226 2 offs interval.start) 8 .a2 .a4 (slotPtr c index) interval.stop (offs+8)
      rfl ((word_store_reg _ _ _ _ _ _ _ _).trans known.cursor) ((word_store_reg _ _ _ _ _ _ _ _).trans known.stop)
      dest (by omega) alignedHi
    rw [← dest] at fetched
    exact fetched
  have vLive : stable c v := word_store_live input.1 uLive 228 2 (offs+8) _ fit
  let w := countStoreState load c v 230 4 ((BitVec.ofNat 64 count).setWidth 8)
  have getV (r : ScratchGPR) : ScratchGPR.get v r = ScratchGPR.get s r := by rw [word_store_reg, word_store_reg]
  have step230 : transition load v (siteObs load 230 4 [⟨.write, c.list, 1⟩]) w :=
    store_count input vLive (by decide +kernel) (word_store_pc load c u 228 2 (offs+8) interval.stop) .a3 .a0
      (BitVec.ofNat 64 count) rfl ((getV _).trans known.list) ((getV _).trans known.countReg)
  have wLive : stable c w := count_store_live input.1 vLive 230 4 _
  let x := advance load w 234 2 .a0 0
  have step234 : transition load w (siteObs load 234 2) x :=
    step_addi input.1 input.2 wLive (by decide +kernel) (count_store_pc _ _ _ _ _ _) 0 (.Regidx 0) .a0 0 rfl
      (read_zero _)
  have xLive : stable c x := advance_live wLive 234 2 .a0 0
  let t := returnState load x 236 2
  have step236 : transition load x (siteObs load 236 2) t :=
    step_ret input.1 input.2 xLive (by decide +kernel) (advance_pc _ _ _ _ _ _) rfl
  have done : registered.complete load c t := return_pc _ _ _ _
  refine ⟨t, .next step226 (.next step228 (.next step230 (.next step234 (.next step236 (.nil _))))),
    done, ⟨done, return_live xLive _ _⟩, ?_, ?_, ?_⟩
  · change (ScratchGPR.get t .a0).getD 0 = 0
    rw [return_reg, advance_reg]
    rfl
  · change (ScratchGPR.get t .a0).isSome = true
    rw [return_reg, advance_reg]
    rfl
  · have loc : c.list.toNat+offs = RangesRemove.slotAddress c.list.toNat index := by
      unfold RangesRemove.slotAddress
      dsimp [offs]
      omega
    rw [return_bytes, advance_data, count_store_bytes input, word_store_bytes input _ _ _ _ fit,
      word_store_bytes input _ _ _ _ (by omega), count_byte, loc, ← Nat.add_assoc c.list.toNat offs 8, loc]

theorem finish_ack_reject (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (live : stable c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 242)) :
    ∃ t, Chain (transition load) s [siteObs load 242 2, siteObs load 244 2] t ∧
      registered.complete load c t ∧ registered.abi load c t ∧ registered.status t = 1 ∧
      bytes c t = bytes c s := by
  let u := advance load s 242 2 .a0 1
  let t := returnState load u 244 2
  have first : transition load s (siteObs load 242 2) u :=
    step_addi input.1 input.2 live (by decide +kernel) pc 1 (.Regidx 0) .a0 0 rfl (read_zero _)
  have uLive : stable c u := advance_live live 242 2 .a0 1
  have second : transition load u (siteObs load 244 2) t :=
    step_ret input.1 input.2 uLive (by decide +kernel) (advance_pc _ _ _ _ _ _) rfl
  have done : registered.complete load c t := return_pc _ _ _ _
  refine ⟨t, .next first (.next second (.nil _)), done, ⟨done, return_live uLive _ _⟩, ?_, ?_⟩
  · change (ScratchGPR.get t .a0).getD 0 = 1
    rw [return_reg, advance_reg]
    rfl
  · rw [return_bytes, advance_data]

end Quic.RangesAdd.RISCV64
