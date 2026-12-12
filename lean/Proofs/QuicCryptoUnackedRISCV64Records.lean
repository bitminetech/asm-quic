import Proofs.QuicCryptoUnackedRISCV64Frames

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


def liveTrace (base : Baseline.Address) (b : Layout) (j : Nat) : List Access :=
  [readByteAt base 58 4 (address (b.slot j) flagsOffset), plain base 62 4, plain base 66 4]

def spaceTrace (base : Baseline.Address) (b : Layout) (j : Nat) : List Access :=
  [readByteAt base 70 4 (address (b.slot j) spaceOffset), plain base 74 4]

def countTrace (base : Baseline.Address) (b : Layout) (j : Nat) : List Access :=
  [readByteAt base 78 4 (address (b.slot j) frameCountOffset), plain base 82 4]

def recordTrace (base : Baseline.Address) (b : Layout) (j : Nat) : RecordShape → List Access
  | .dead => liveTrace base b j
  | .unrelated => liveTrace base b j ++ spaceTrace base b j
  | .selected refs => liveTrace base b j ++ spaceTrace base b j ++ countTrace base b j ++ framesTrace base b j 0 refs

theorem livenessStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n : Nat} {best : UInt64} (row : j < s.layout.count) (h : RingRegs s l m 58 j n best) :
    ∃ t, Executes (liveTrace l.actualEntry s.layout j) m t ∧
      RingRegs s l t (if (s.layout.record s.slots j).live then 70 else 126) j n best := by
  let b := s.layout
  let f := byte s (address (b.slot j) flagsOffset)
  let live := (b.record s.slots j).live
  obtain ⟨a, wa, ua⟩ := load58 e h.frame h.pc h.mem h.slot
    (rfl : b.slot j + 19 = address (b.slot j) flagsOffset)
    (.inl (fit_slot e.wellFormed row (by decide) (by decide)))
  have ra := h.updateSame ua (by decide)
  obtain ⟨b, wb, ub⟩ := alu62 e ra.frame ra.pc ua.value
  have rb := ra.updateSame ub (by decide)
  have masked : (f.setWidth 64 &&& 1) = (if live then 1 else 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change ((f.setWidth 64) &&& (1#64)).getLsbD i = _
    rw [BitVec.getLsbD_and, BitVec.getLsbD_one]
    cases i with
    | zero =>
      have bit : f.getLsbD 0 = live := e.layout.live j row
      rw [BitVec.getLsbD_setWidth]
      simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Bool.and_true, bit]
      cases live <;> rfl
    | succ i =>
      simp only [Nat.succ_ne_zero, decide_false, Bool.and_false]
      cases live <;> simp [BitVec.getLsbD_one]
  have branch : (if branchCond (f.setWidth 64 &&& 1) 0 .BEQ then 126 else 70) =
      (if live then 70 else 126) := by
    rw [masked]
    cases live <;> rfl
  obtain ⟨t, wt, ut⟩ := branch66 e rb.frame rb.pc ub.value _ branch
  exact ⟨t, append wa (append wb wt), rb.transfer ut⟩

theorem spaceStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n : Nat} {best : UInt64} (row : j < s.layout.count)
    (live : (s.layout.record s.slots j).live = true) (h : RingRegs s l m 70 j n best) :
    ∃ t, Executes (spaceTrace l.actualEntry s.layout j) m t ∧
      RingRegs s l t (if (s.layout.record s.slots j).space = s.layout.space then 78 else 126) j n best := by
  let b := s.layout
  let packetSpace := (b.record s.slots j).space
  obtain ⟨a, wa, ua⟩ := load70 e h.frame h.pc h.mem h.slot
    (rfl : b.slot j + 18 = address (b.slot j) spaceOffset)
    (.inl (fit_slot e.wellFormed row (by decide) (by decide)))
  have value : Holds a .x7 (packetSpace.toBitVec.setWidth 64) := by
    have read : byte s (b.slot j + 18) = packetSpace.toBitVec := e.layout.recordSpace j row live
    exact (congrArg (BitVec.setWidth 64) read) ▸ ua.value
  have ra := h.updateSame ua (by decide)
  have matchWord : packetSpace.toBitVec.setWidth 64 = b.space.toBitVec.setWidth 64 ↔ packetSpace = b.space := by
    rw [BitVec.toNat_eq]
    simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by have := packetSpace.toNat_lt; omega : packetSpace.toNat < 2^64),
      Nat.mod_eq_of_lt (by have := b.space.toNat_lt; omega : b.space.toNat < 2^64), UInt8.toNat_inj]
  have branch : (if branchCond (packetSpace.toBitVec.setWidth 64) (b.space.toBitVec.setWidth 64) .BNE then 126 else 78) =
      (if packetSpace = b.space then 78 else 126) := by
    by_cases yes : packetSpace = b.space
    · simp [branchCond, yes]
    · have no := fun eq => yes (matchWord.mp eq)
      simpa [branchCond, yes] using no
  obtain ⟨t, wt, ut⟩ := branch74 e ra.frame ra.pc value ra.fixed.space _ branch
  exact ⟨t, append wa wt, ra.transfer ut⟩

theorem countStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n : Nat} {best : UInt64} (row : j < s.layout.count)
    (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space) (h : RingRegs s l m 78 j n best) :
    ∃ t, Executes (countTrace l.actualEntry s.layout j) m t ∧
      FrameRegs s l t 86 j n 0 (s.layout.record s.slots j).frames.length best := by
  let b := s.layout
  let nframe := (b.record s.slots j).frames.length
  have lim : nframe ≤ 6 := e.wellFormed.frameLimit j row live space
  obtain ⟨a, wa, ua⟩ := load78 e h.frame h.pc h.mem h.slot
    (rfl : b.slot j + 20 = address (b.slot j) frameCountOffset)
    (.inl (fit_slot e.wellFormed row (by decide) (by decide)))
  have value : Holds a .x7 (BitVec.ofNat 64 nframe) := by
    have width : (BitVec.ofNat 8 nframe).setWidth 64 = BitVec.ofNat 64 nframe := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nframe < 2^8)]
    have read : byte s (b.slot j + 20) = BitVec.ofNat 8 nframe := e.layout.frameCount j row live space
    exact ((congrArg (BitVec.setWidth 64) read).trans width) ▸ ua.value
  have ra := h.updateSame ua (by decide)
  obtain ⟨t, wt, ut⟩ := alu82 e ra.frame ra.pc ra.slot
  have ptr : Holds t .x13 (framePtr b j 0) := ut.value
  exact ⟨t, append wa wt, ra.updateSame ut (by decide), ptr,
    ut.keep value (by decide) (by decide) (by decide)⟩

theorem inspectRecord {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n : Nat} {best : UInt64} (row : j < s.layout.count) (h : RingRegs s l m 58 j n best) :
    ∃ t, Executes (recordTrace l.actualEntry s.layout j
      (recordShape s.layout.space (s.layout.record s.slots j))) m t ∧
      RingRegs s l t 126 j n (recordMin s.layout.space best (s.layout.record s.slots j)) := by
  let p := s.layout.record s.slots j
  obtain ⟨a, wa, ra⟩ := livenessStep e row h
  cases live : p.live
  · have done : RingRegs s l a 126 j n best := by simpa only [p, live, Bool.false_eq_true, if_false] using ra
    exact ⟨a, by simpa [recordTrace, recordShape, ← show p = s.layout.record s.slots j from rfl, live] using wa,
      by simpa [recordMin, ← show p = s.layout.record s.slots j from rfl, live] using done⟩
  · have more : RingRegs s l a 70 j n best := by simpa only [p, live, if_true] using ra
    obtain ⟨b, wb, rb⟩ := spaceStep e row live more
    by_cases space : p.space = s.layout.space
    · have selected : RingRegs s l b 78 j n best := by simpa only [p, space, if_true] using rb
      obtain ⟨c, wc, rc⟩ := countStep e row live space selected
      obtain ⟨t, wt, rt⟩ := scanFrames e row live space p.frames List.drop_zero rc
      refine ⟨t, ?_, ?_⟩
      · simpa [recordTrace, recordShape, ← show p = s.layout.record s.slots j from rfl,
          live, space, List.append_assoc] using append wa (append wb (append wc wt))
      · simpa [recordMin, ← show p = s.layout.record s.slots j from rfl, live, space] using rt
    · have done : RingRegs s l b 126 j n best := by simpa only [p, space, if_false] using rb
      exact ⟨b, by simpa [recordTrace, recordShape, ← show p = s.layout.record s.slots j from rfl, live, space] using append wa wb,
        by simpa [recordMin, ← show p = s.layout.record s.slots j from rfl, live, space] using done⟩

end Quic.CryptoUnacked.RISCV64
