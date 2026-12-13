import Proofs.QuicRecvPNX86DataBounds

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

theorem countRead {os : OS} (g : Guest) : dataRead (os := os) g (some (g.layout.space.base+72,8)) :=
  Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))

theorem countWrite {os : OS} (g : Guest) (slots : Nat) :
    dataWrite (os := os) g true true slots (some (g.layout.space.base+72,8)) :=
  Or.inr (Or.inr ⟨rfl, Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)

theorem rangeRead {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    (legal : (machineCount g).toNat ≤ 12) {i h : Nat} (idx : i < (machineCount g).toNat)
    (half : h ≤ 8) :
    dataRead (os := os) g (some (addr (slot g i) h,8)) :=
  Or.inr (Or.inr (Or.inr ⟨legal, slotFitFor loaded legal idx half⟩))

theorem rangeWrite {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {n i h : Nat} (legal : n ≤ 12) (idx : i < n) (half : h ≤ 8) :
    dataWrite (os := os) g true true n (some (addr (slot g i) h,8)) :=
  Or.inr (Or.inr ⟨rfl, Or.inr (slotFitFor loaded legal idx half)⟩)

theorem leafStackRead {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {off : Nat} (fit : off+8 ≤ 96) :
    dataRead (os := os) g (some (addr (frame g.machine) off,8)) :=
  asStackRead (localFit loaded fit)

namespace Insert
open Quic.RangeInsert.X86_64 hiding addr

private def copyCell (g : Guest) (i : Nat) : Address := rangeAddr g.layout.space.base i - 80

private theorem destCells (g : Guest) (i : Nat) :
    copyCell g i + 80 = addr (slot g i) 0 ∧ copyCell g i + 88 = addr (slot g i) 8 := by
  change rangeAddr g.layout.space.base i - 80 + 80 = addr (slot g i) 0 ∧
    rangeAddr g.layout.space.base i - 80 + 88 = addr (slot g i) 8
  simp only [rangeAddr, slot, Linked.addr]
  constructor <;> bv_omega

private theorem sourceCells (g : Guest) (i : Nat) :
    copyCell g (i+1) + 64 = addr (slot g i) 0 ∧ copyCell g (i+1) + 72 = addr (slot g i) 8 := by
  simp only [copyCell, rangeAddr, slot, Linked.addr, Nat.mul_add, BitVec.ofNat_add]
  constructor <;> bv_omega

private theorem loopData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {cursor fuel : Nat} (legal : (machineCount g).toNat ≤ 12)
    (readBound : cursor ≤ (machineCount g).toNat) (writeBound : cursor < min ((machineCount g).toNat+1) 12)
    (fuelBound : fuel ≤ cursor) :
    dataBounds (os := os) g true true (min ((machineCount g).toNat+1) 12)
      ((loopTrace base g.layout.space.base cursor fuel).map (traceAccess base)) := by
  induction fuel generalizing cursor with
  | zero => change dataBounds g true true _ []; simp [dataBounds]
  | succ fuel ih =>
    simp only [loopTrace, List.map_append]
    apply dataAppend _ (ih (by omega) (by omega) (by omega))
    have pos : 0 < cursor := by omega
    have atNext : (cursor - 1) + 1 = cursor := by omega
    unfold iterationTrace
    simp only [List.map_cons, List.map_nil]
    bounds_vector
    all_goals
      simp only [traceAccess, access, dataEvent, event, Option.map_none, Option.map_some, dataRead, dataWrite, true_and, and_true]
    · have address := (sourceCells g (cursor-1)).1
      rw [atNext] at address
      have fits := rangeRead loaded legal (i := cursor-1) (h := 0) (by omega) (by decide)
      rw [← address] at fits
      exact fits
    · have fits := rangeRead loaded legal (i := cursor-1) (h := 8) (by omega) (by decide)
      have address := (sourceCells g (cursor-1)).2
      rw [atNext] at address
      rw [← address] at fits
      exact fits
    · have fits := rangeWrite loaded (n := min ((machineCount g).toNat+1) 12) (i := cursor) (h := 0) (by omega) writeBound (by decide)
      rw [← (destCells g cursor).1] at fits
      simpa only [copyCell, dataWrite, true_and] using fits
    · have fits := rangeWrite loaded (n := min ((machineCount g).toNat+1) 12) (i := cursor) (h := 8) (by omega) writeBound (by decide)
      rw [← (destCells g cursor).2] at fits
      simpa only [copyCell, dataWrite, true_and] using fits

private theorem entryData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {s : Cpu} (space : s.regs.rdi = g.layout.space.base) (stack : s.regs.rsp = frame g.machine)
    (idxPtr : s.regs.rsi = addr (frame g.machine) 24) (pnPtr : s.regs.rdx = addr (frame g.machine) 32)
    (legal : (count s).toNat ≤ 12) (within : (index s).toNat ≤ (count s).toNat) (slots : Nat) :
    dataBounds (os := os) g true true slots ((entryTrace base s).map (traceAccess base)) := by
  by_cases discard : (index s).toNat = 12 <;> by_cases full : (count s).toNat = 12 <;>
    simp (disch := assumption) only [entryTrace, preloadTrace, discardTrace, if_neg (Nat.not_lt.mpr legal),
      if_neg (Nat.not_lt.mpr within), if_pos, if_neg, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil] <;> bounds_vector
  all_goals
    simp only [traceAccess, access, dataEvent, event, Option.map_none, Option.map_some,
      dataRead, dataWrite, true_and, and_true, space, idxPtr, pnPtr, stack]
  all_goals first
    | exact countRead g
    | exact leafStackRead loaded (off := 24) (by decide)
    | exact leafStackRead loaded (off := 32) (by decide)
    | rw [← zeroAddress (frame g.machine)]
      exact leafStackRead loaded (off := 0) (by decide)

private theorem exitData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {i slots : Nat} (legal : slots ≤ 12) (within : i < slots) :
    dataBounds (os := os) g true true slots
      ((exitTrace base (copyCell g i) g.layout.space.base (frame g.machine)).map (traceAccess base)) := by
  simp only [exitTrace, discardTrace, List.map_append, List.map_cons, List.map_nil]
  apply dataAppend
  · bounds_vector
    all_goals simp only [traceAccess, access, dataEvent, event, Option.map_none, Option.map_some, dataRead, dataWrite, true_and, and_true]
    · rw [(destCells g i).1]
      simpa only [dataWrite, true_and] using rangeWrite loaded legal within (h := 0) (by decide)
    · rw [(destCells g i).2]
      simpa only [dataWrite, true_and] using rangeWrite loaded legal within (h := 8) (by decide)
    · simpa only [dataWrite, true_and] using countWrite (os := os) g slots
  · bounds_vector
    all_goals simp only [traceAccess, access, dataEvent, event, Option.map_none, Option.map_some, dataRead, dataWrite, true_and, and_true]
    rw [← zeroAddress (frame g.machine)]
    exact leafStackRead loaded (off := 0) (by decide)

theorem helperData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {s : Cpu} (space : s.regs.rdi = g.layout.space.base) (stack : s.regs.rsp = frame g.machine)
    (idxPtr : s.regs.rsi = addr (frame g.machine) 24) (pnPtr : s.regs.rdx = addr (frame g.machine) 32)
    (ct : count s = machineCount g) (legal : (machineCount g).toNat ≤ 12) (within : (index s).toNat ≤ (machineCount g).toNat) :
    dataBounds (os := os) g true true (min ((machineCount g).toNat+1) 12)
      ((callTrace base s).map (traceAccess base)) := by
  have entry := entryData loaded (base := base) space stack idxPtr pnPtr (ct.symm ▸ legal) (ct.symm ▸ within)
    (min ((machineCount g).toNat+1) 12)
  unfold callTrace
  split
  · rename_i active
    dsimp only
    simp only [List.map_append, space, stack]
    refine dataAppend (dataAppend entry ?_) ?_
    · have pos : (insertionCursor s).toNat = min (machineCount g).toNat 11 := by
        unfold insertionCursor
        rw [ct]
        split
        · rename_i full
          have number : machineCount g = 12#64 := BitVec.eq_of_toNat_eq full
          simp [number]
        · omega
      exact loopData loaded (base := base) (cursor := (insertionCursor s).toNat)
        (fuel := (insertionCursor s).toNat - (index s).toNat) legal (by omega) (by omega) (by omega)
    · exact exitData loaded (base := base) (i := (index s).toNat) (slots := min ((machineCount g).toNat+1) 12) (by omega) (by omega)
  · exact entry

end Insert

namespace Remove
open Quic.RangeRemove.X86_64 hiding addr

private theorem sourceCells (g : Guest) (i : Nat) :
    rangeAddr g.layout.space.base (i+1) = addr (slot g (i+1)) 0 ∧
    rangeAddr g.layout.space.base (i+1) + 8 = addr (slot g (i+1)) 8 := by
  simp [rangeAddr, slot, Linked.addr]

private theorem destCells (g : Guest) (i : Nat) :
    rangeAddr g.layout.space.base (i+1) - 16 = addr (slot g i) 0 ∧
    rangeAddr g.layout.space.base (i+1) - 8 = addr (slot g i) 8 := by
  simp only [rangeAddr, slot, Linked.addr, Nat.mul_add, BitVec.ofNat_add]
  constructor <;> bv_omega

private theorem loopData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {cursor fuel : Nat} (legal : (machineCount g).toNat ≤ 12)
    (bound : cursor + fuel < (machineCount g).toNat) :
    dataBounds (os := os) g true true (machineCount g).toNat
      ((loopTrace base g.layout.space.base cursor fuel).map (traceAccess base)) := by
  induction fuel generalizing cursor with
  | zero => change dataBounds g true true _ []; simp [dataBounds]
  | succ fuel ih =>
    simp only [loopTrace, List.map_append]
    apply dataAppend _ (ih (by omega))
    unfold iterationTrace
    simp only [List.map_cons, List.map_nil]
    bounds_vector
    all_goals
      simp only [traceAccess, access, dataEvent, event, Option.map_none, Option.map_some,
        dataRead, dataWrite, true_and, and_true]
    · rw [(sourceCells g cursor).1]
      exact rangeRead loaded legal (i := cursor+1) (h := 0) (by omega) (by decide)
    · rw [(destCells g cursor).1]
      simpa only [dataWrite, true_and] using rangeWrite loaded legal (i := cursor) (h := 0) (by omega) (by decide)
    · rw [(sourceCells g cursor).2]
      exact rangeRead loaded legal (i := cursor+1) (h := 8) (by omega) (by decide)
    · rw [(destCells g cursor).2]
      simpa only [dataWrite, true_and] using rangeWrite loaded legal (i := cursor) (h := 8) (by omega) (by decide)

theorem helperData {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {base : Address} {s : Cpu} (space : s.regs.rdi = g.layout.space.base) (stack : s.regs.rsp = frame g.machine)
    (idxPtr : s.regs.rsi = addr (frame g.machine) 32)
    (ct : count s = machineCount g) (legal : (machineCount g).toNat ≤ 12)
    (within : (index s).toNat < (machineCount g).toNat) :
    dataBounds (os := os) g true true (machineCount g).toNat
      ((callTrace base s).map (traceAccess base)) := by
  simp only [callTrace, ct, if_pos (And.intro legal within), space, stack, List.map_append]
  refine dataAppend (dataAppend ?_ ?_) ?_
  · simp only [entryTrace, ct, if_neg (Nat.not_lt.mpr legal), if_neg (Nat.not_le.mpr within),
      preloadTrace, safeTrace, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    bounds_vector
    all_goals simp only [traceAccess, access, dataEvent, event, Option.map_none, Option.map_some,
      dataRead, dataWrite, true_and, and_true, space, idxPtr]
    · exact countRead g
    · exact leafStackRead loaded (off := 32) (by decide)
  · exact loopData loaded (base := base) (cursor := (index s).toNat)
      (fuel := (machineCount g).toNat - 1 - (index s).toNat) legal (by omega)
  · simp only [exitTrace, List.map_cons, List.map_nil]
    bounds_vector
    all_goals simp only [traceAccess, access, dataEvent, event, Option.map_none, Option.map_some,
      dataRead, dataWrite, true_and, and_true]
    · simpa only [dataWrite, true_and] using countWrite (os := os) g (machineCount g).toNat
    · rw [← zeroAddress (frame g.machine)]
      exact leafStackRead loaded (off := 0) (by decide)

end Remove

end Quic.RecvPN.X86_64
