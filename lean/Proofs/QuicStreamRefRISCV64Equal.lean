import Proofs.QuicStreamRefRISCV64Run
import Proofs.QuicStreamRefBytes

noncomputable section
namespace Quic.StreamRef.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline Quic.Put24.Contract Quic.AddRef

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem offsetFold (p : Word) (i j : Nat) :
    p + BitVec.ofNat 64 (i + j) = p + BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem offsetNat (p : Word) (i : Nat) (h : p.toNat + i < 2 ^ 64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  have small : i < 2 ^ 64 := by omega
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt h]

private theorem fitsOffset {p : Word} {capacity n width : Nat}
    (extent : (Region.mk p capacity).Valid) (positive : 0 < width) (endFits : n + width ≤ capacity) :
    fits ⟨p, capacity⟩ (p + BitVec.ofNat 64 n) width := by
  have valid : p.toNat + capacity ≤ 2 ^ 64 := extent
  unfold fits
  dsimp only
  rw [offsetNat p n (by omega)]
  omega

private theorem slotAt (c : Call) :
    targetSlot c = c.packet + BitVec.ofNat 64 (slotOffset (used c).toNat) := by
  unfold targetSlot slotOffset refsOffset refSize
  change c.packet + (used c <<< 4) + 64#64 = _
  rw [show c.packet + (used c <<< 4) + 64#64 =
    c.packet + (64#64 + (used c <<< 4)) by ac_rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mul_comm]

private theorem slotRange (c : Call) (h : (used c).toNat < capacity) :
    slotOffset (used c).toNat + 16 ≤ packetSize := by
  have count : (used c).toNat < 6 := h
  simp [slotOffset, refsOffset, refSize, packetSize, capacity]
  omega

private theorem runUnique (c : Call) (e : Entry c) (t : RAMMachine) (h : run c t) :
    t = returned c := by
  have proved := fetched_retirement e
  unfold run at h proved
  rw [proved] at h
  exact ((EStateM.Result.ok.inj h).2).symm

private theorem observedUnique {sites : List Nat} {s t u : RAMMachine} {left right : List Event}
    (a : Observed sites s left t) (b : Observed sites s right u) : left = right ∧ t = u := by
  induction a generalizing right u with
  | done => cases b; exact ⟨rfl, rfl⟩
  | next head _ ih =>
    cases b with
    | next other tail =>
      rw [head] at other
      cases (EStateM.Result.ok.inj other).2
      obtain ⟨sameTrace, sameLast⟩ := ih tail
      exact ⟨congrArg _ sameTrace, sameLast⟩

private theorem wordByte (s : RAMMachine) (p w : Word) (i : Nat) (hi : i < 8) :
    physicalByte (patchWord s p w) (p + BitVec.ofNat 64 i) = littleEndianByte w i := by
  unfold physicalByte littleEndianByte
  rw [patchWord_byte s p w i hi]
  rfl

private theorem wordFrame (s : RAMMachine) (p w addr : Word)
    (apart : ∀ i, i < 8 → addr ≠ p + BitVec.ofNat 64 i) :
    physicalByte (patchWord s p w) addr = physicalByte s addr := by
  unfold physicalByte
  rw [patchWord_outside]
  intro j hj equal
  exact apart j hj (BitVec.eq_of_toNat_eq equal)

private theorem storedHeader (c : Call) : (frameRef c).header = lo c := by
  unfold frameRef reference pack kind generation slot lo FrameRef.header
  dsimp only
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i
    = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i =
    22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33
    ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨
    i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i
    = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat first | rw [BitVec.getLsbD_append] |
      simp (config := {decide := true}) only [mappedBytes,
      BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_zero,
      BitVec.getLsbD_of_ge, Nat.testBit_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false, decide_true, decide_false,
      BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc]) <;> rfl


private theorem localReference (c : Call) (e : Entry c) : referenceBytes c e (returned c) := by
  intro i within
  have increment : used c + 1 = BitVec.ofNat 64 ((used c).toNat + 1) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  have high : c.highPhysical = e.backing + BitVec.ofNat 64 (slotOffset (used c).toNat + 8) := by
    rw [e.highBacking, e.lowBacking, offsetFold]
    rfl
  unfold physicalByte
  rw [returned_memory, high, e.lowBacking, e.countBacking, increment]
  rw [← storedHeader, show hi c = (frameRef c).offsetLength by rfl]
  exact append_window physicalByte patchWord wordByte wordFrame c.initial e.backing (frameRef c)
    (used c).toNat i e.capacity e.backingExtent within

private theorem fetchFootprint (c : Call) (e : Entry c) (off : Nat) (h : off ∈ offsets) :
    ∀ a w, (a,w) ∈ fetches (c.base + BitVec.ofNat 64 off) off → fits ⟨c.base, 54⟩ a w := by
  have room : off + 4 ≤ 54 := by
    simp only [offsets, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    omega
  have atWord := fitsOffset (n := off) (width := 4) e.codeExtent (by decide) room
  have atLow := fitsOffset (n := off) (width := 2) e.codeExtent (by decide) (by omega)
  have atHigh : fits ⟨c.base, 54⟩ (c.base + BitVec.ofNat 64 off + 2) 2 := by
    change fits ⟨c.base, 54⟩ (c.base + BitVec.ofNat 64 off + BitVec.ofNat 64 2) 2
    rw [← offsetFold]
    exact fitsOffset e.codeExtent (by decide) (by omega)
  intro a w found
  unfold fetches at found
  split at found
  · simpa using (show ∀ a w, (a,w) = (c.base + BitVec.ofNat 64 off, 4) → fits ⟨c.base, 54⟩ a w from
      fun _ _ eq => by cases eq; exact atWord) a w (by simpa using found)
  split at found
  · have eq : (a,w) = (c.base + BitVec.ofNat 64 off, 2) := by simpa using found
    cases eq
    exact atLow
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at found
    rcases found with eq | eq <;> cases eq
    · exact atLow
    · exact atHigh

private theorem localFootprint (c : Call) (e : Entry c) :
    ∀ event ∈ publicTrace c, Fits c event := by
  have endFit := slotRange c e.capacity
  have countFit : fits ⟨c.packet, packetSize⟩ (c.packet + 48#64) 8 :=
    fitsOffset (n := 48) e.packetExtent (by decide) (by decide)
  have kindFit : fits ⟨c.kindPtr, 8⟩ c.kindPtr 1 := by
    simpa using fitsOffset (n := 0) e.kindExtent (width := 1) (by decide) (by decide)
  have generationFit : fits ⟨c.generationPtr, 4⟩ c.generationPtr 2 := by
    simpa using fitsOffset (n := 0) e.generationExtent (width := 2) (by decide) (by decide)
  have slotFit : fits ⟨c.slotPtr, 8⟩ c.slotPtr 4 := by
    simpa using fitsOffset (n := 0) e.slotExtent (width := 4) (by decide) (by decide)
  have dstFit : fits ⟨c.packet, packetSize⟩ (targetSlot c) 8 := by
    rw [slotAt]
    exact fitsOffset e.packetExtent (by decide) (by omega)
  have dstHiFit : fits ⟨c.packet, packetSize⟩ (targetSlot c + 8#64) 8 := by
    rw [slotAt]
    change fits ⟨c.packet, packetSize⟩
      (c.packet + BitVec.ofNat 64 (slotOffset (used c).toNat) + BitVec.ofNat 64 8) 8
    rw [← offsetFold]
    exact fitsOffset e.packetExtent (by decide) (by omega)
  intro event found
  unfold publicTrace at found
  obtain ⟨off, inImage, rfl⟩ := List.mem_map.mp found
  refine ⟨fetchFootprint c e off inImage, ?_, ?_⟩
  all_goals
    simp only [offsets, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at inImage
    rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [reads, writes, countFit, kindFit, generationFit, slotFit, dstFit, dstHiFit]

private theorem statusProof : status := by
  intro c e t h
  rw [runUnique c e t h, returned_status]

private theorem outputProof : output := by
  intro c e t h
  rw [runUnique c e t h]
  exact localReference c e

private theorem frameProof : frame := by
  intro c e t h i outsideLow outsideHigh outsideCount
  rw [runUnique c e t h, returned_memory, patchWord_outside _ _ _ _ outsideCount,
    patchWord_outside _ _ _ _ outsideHigh, patchWord_outside _ _ _ _ outsideLow]

private theorem returnedProof : returnedState := by
  intro c e t h
  rw [runUnique c e t h]
  refine ⟨returned_pc c, ?_, returned_regs c⟩
  rw [returned_regs c .x2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  exact e.stackReg

private theorem executionProof : execution :=
  fun c e => ⟨returned c, fetched_retirement e, observed_retirement e⟩

private theorem footprintProof : footprint := by
  intro c e events t observed
  have eq := (observedUnique observed (observed_retirement e)).1
  exact ⟨eq, eq ▸ localFootprint c e⟩

private theorem traceProof : traceGuarantee := by
  intro c d ec ed a b t u ha hb hp
  rw [(observedUnique ha (observed_retirement ec)).1,
    (observedUnique hb (observed_retirement ed)).1]
  rcases hp with ⟨pc, p, k, g, i, count⟩
  simp [publicTrace, targetSlot, pc, p, k, g, i, count]

private theorem loadProof : LoadPreserved .linuxRV := by
  intro load
  rw [load.callIdentity, load.entryIdentity, ← load.linkedTarget]
  bv_omega

private theorem rollbackProof : rollback := by
  intro c e t h failure
  exact (failure (statusProof c e t h)).elim

theorem count_mutation : CountMutation := by
  intro c e
  refine ⟨returned c, fetched_retirement e, observed_retirement e, ?_⟩
  intro unchanged
  have byte := unchanged 0 (by decide)
  rw [returned_memory, patchWord_byte _ _ _ 0 (by decide), e.readCount.entryBytes 0 (by decide)] at byte
  have same := Option.some.inj byte
  change ((used c + 1) >>> (8 * 0 : Nat)).setWidth 8 =
    (used c >>> (8 * 0 : Nat)).setWidth 8 at same
  simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at same
  have old : (used c).toNat < 6 := e.capacity
  have h := congrArg BitVec.toNat same
  simp [BitVec.toNat_setWidth, BitVec.toNat_add] at h
  omega

theorem linux_equal : LinuxExpected := by
  exact ⟨statusProof, statusProof, outputProof, outputProof, rollbackProof,
    ⟨statusProof, outputProof⟩, ⟨footprintProof, frameProof⟩,
    ⟨⟨footprintProof, frameProof⟩, footprintProof⟩,
    ⟨executionProof, footprintProof⟩, footprintProof, footprintProof, footprintProof,
    footprintProof, footprintProof, ⟨loadProof, returnedProof⟩,
    ⟨⟨footprintProof, frameProof⟩, footprintProof⟩,
    footprintProof, executionProof, ⟨executionProof, footprintProof⟩, ⟨outputProof, frameProof⟩,
    traceProof, traceProof, (fun cost c d ec ed a b t u ha hb eq =>
      congrArg (fun events => (events.map cost).sum) (traceProof c d ec ed a b t u ha hb eq)),
    ⟨outputProof, frameProof⟩, (fun cost c d ec ed a b t u ha hb eq =>
      congrArg (fun events => (events.map cost).sum) (traceProof c d ec ed a b t u ha hb eq)),
    footprintProof, ⟨rollbackProof, footprintProof⟩, footprintProof, footprintProof⟩

end Quic.StreamRef.RISCV64
