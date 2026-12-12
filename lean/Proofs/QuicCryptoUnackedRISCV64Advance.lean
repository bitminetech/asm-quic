import Proofs.QuicCryptoUnackedRISCV64Ring

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


def advanceTrace (base : Baseline.Address) (b : Layout) (j : Nat) : List Access :=
  [plain base 126 4, plain base 130 4] ++
    (if address (b.slot j) recordSize = ringEnd b then [plain base 134 2] else []) ++
    [plain base 136 2, plain base 138 4]

theorem advanceIndex {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} {j remaining : Nat} {best : UInt64}
    (row : j < s.layout.count) (bound : remaining + 1 ≤ s.layout.count)
    (h : RingRegs s l m 136 (j+1) (remaining+1) best) :
    ∃ t, Executes [plain l.actualEntry 136 2, plain l.actualEntry 138 4] m t ∧
      RingRegs s l t (if remaining = 0 then 142 else 58) (j+1) remaining best := by
  obtain ⟨a, w136, u136⟩ := alu136 e h.frame h.pc h.count
  have n136 : Holds a .x16 (BitVec.ofNat 64 remaining) := by
    have eq : BitVec.ofNat 64 (remaining+1) + (-1 : BitVec 64) = BitVec.ofNat 64 remaining := by
      rw [BitVec.ofNat_add]
      bv_omega
    exact eq ▸ u136.value
  have countNonzero : (BitVec.ofNat 64 remaining != 0) = decide (remaining ≠ 0) := by
    have lim := countBound e.wellFormed
    by_cases empty : remaining = 0
    · simp [empty]
    · have nonzero : BitVec.ofNat 64 remaining ≠ 0 := by
        intro eq
        have n := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at n
        exact empty n
      simpa [empty] using nonzero
  have target : (if branchCond (BitVec.ofNat 64 remaining) 0 .BNE then 58 else 142) =
      (if remaining = 0 then 142 else 58) := by
    simp only [branchCond, countNonzero, decide_eq_true_eq]
    by_cases empty : remaining = 0 <;> simp [empty]
  obtain ⟨t, w138, u138⟩ := branch138 e u136.frame u136.pc n136 _ target
  refine ⟨t, append w136 w138, u138.frame, u138.pc, u138.mem.trans (u136.mem.trans h.mem),
    (h.fixed.update u136 (by decide) (by decide) (by decide) (by decide)).transfer u138, ?_,
    u138.keep n136 (by decide) (by decide), ?_⟩
  · exact u138.keep (u136.keep h.slot (by decide) (by decide) (by decide)) (by decide) (by decide)
  · exact u138.keep (u136.keep h.best (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem advanceSlot {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} {j remaining : Nat} {best : UInt64}
    (row : j < s.layout.count) (bound : remaining + 1 ≤ s.layout.count)
    (h : RingRegs s l m 126 j (remaining+1) best) :
    ∃ t, Executes (advanceTrace l.actualEntry s.layout j) m t ∧
      RingRegs s l t (if remaining = 0 then 142 else 58) (j+1) remaining best := by
  let b := s.layout
  let base := l.actualEntry
  let next := address (b.slot j) recordSize
  have nextSlot : (if next = ringEnd b then b.ring else next) = b.slot (j+1) :=
    slot_successor e.wellFormed row
  obtain ⟨a, wa, ua⟩ := alu126 e h.frame h.pc h.slot
  have nextPtr : Holds a .x6 next := ua.value
  have fixed := h.fixed.update ua (by decide) (by decide) (by decide) (by decide)
  have last := ua.keep h.count (by decide) (by decide) (by decide)
  have best := ua.keep h.best (by decide) (by decide) (by decide)
  have ma := ua.mem.trans h.mem
  by_cases wrap : next = ringEnd b
  · have branch : (if branchCond next (ringEnd b) .BNE then 136 else 134) = 134 := by simp [branchCond, wrap]
    obtain ⟨k, wk, uk⟩ := branch130 e ua.frame ua.pc nextPtr fixed.limit _ branch
    have fk := fixed.transfer uk
    obtain ⟨d, wd, ud⟩ := alu134 e uk.frame uk.pc fk.ring
    have slot : Holds d .x6 (b.slot (j+1)) := by
      simp only [wrap, if_true] at nextSlot
      rw [← nextSlot]
      have eq : (0 : BitVec 64) + b.ring = b.ring := BitVec.zero_add _
      exact eq ▸ ud.value
    have rd : RingRegs s l d 136 (j+1) (remaining+1) _ :=
      ⟨ud.frame, ud.pc, ud.mem.trans (uk.mem.trans ma),
        fk.update ud (by decide) (by decide) (by decide) (by decide), slot,
        ud.keep (uk.keep last (by decide) (by decide)) (by decide) (by decide) (by decide),
        ud.keep (uk.keep best (by decide) (by decide)) (by decide) (by decide) (by decide)⟩
    obtain ⟨t, wt, rt⟩ := advanceIndex e row bound rd
    refine ⟨t, ?_, rt⟩
    simpa [advanceTrace, base, b, ← show next = address (b.slot j) recordSize from rfl, wrap] using
      append wa (append wk (append wd wt))
  · have branch : (if branchCond next (ringEnd b) .BNE then 136 else 134) = 136 := by simp [branchCond, wrap]
    obtain ⟨k, wk, uk⟩ := branch130 e ua.frame ua.pc nextPtr fixed.limit _ branch
    have slot : Holds k .x6 (b.slot (j+1)) := by
      simp only [wrap, if_false] at nextSlot
      exact nextSlot ▸ uk.keep nextPtr (by decide) (by decide)
    have rk : RingRegs s l k 136 (j+1) (remaining+1) _ :=
      ⟨uk.frame, uk.pc, uk.mem.trans ma, fixed.transfer uk, slot,
        uk.keep last (by decide) (by decide), uk.keep best (by decide) (by decide)⟩
    obtain ⟨t, wt, rt⟩ := advanceIndex e row bound rk
    refine ⟨t, ?_, rt⟩
    simpa [advanceTrace, base, b, ← show next = address (b.slot j) recordSize from rfl, wrap] using
      append wa (append wk wt)

end Quic.CryptoUnacked.RISCV64
