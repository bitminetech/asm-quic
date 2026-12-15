import Proofs.QuicRangesAddRISCV64Finish
import Proofs.QuicRangesAddByteOrder

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D
open Quic.RISCV64.LinuxRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

set_option maxHeartbeats 2000000 in
theorem read_word_byte (m : ByteMemory) (src k : Nat) (hk : k < 8) :
    (EthLib.Base.ByteOrder.toLE 8 (readWord m src).toNat).getD k 0 = m (src + k) := by
  rw [littleEndian_byte _ _ hk]
  let get := fun i : Fin 8 => (m (src + i.val)).toBitVec
  have word : readWord m src = get 7 ++ get 6 ++ get 5 ++ get 4 ++ get 3 ++ get 2 ++ get 1 ++ get 0 := by
    have h := littleEndian64 get
    simp only [get, UInt8.ofBitVec_toBitVec] at h
    exact h
  rw [word]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i small
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    repeat' (first | rfl | omega | split)
  all_goals
    simp [get, show (i < 8) = True by simp [small]] <;> congr 2 <;>
      (first | rfl | change _ = i; omega)


def copySlotBytes (memory : ByteMemory) (dst src : Nat) : ByteMemory :=
  fun q => if dst ≤ q ∧ q < dst + 16 then memory (src + (q - dst)) else memory q

theorem readWord_congr (m n : ByteMemory) (address : Nat)
    (preserved : ∀ i < 8, m (address + i) = n (address + i)) :
    readWord m address = readWord n address := by
  unfold readWord
  congr 2
  ext i hi
  simpa using preserved i hi

theorem readWord_after_disjoint_write (m : ByteMemory) (dst src : Nat) (value : Address)
    (apart : dst + 8 ≤ src ∨ src + 8 ≤ dst) :
    readWord (writeWord m dst value) src = readWord m src := by
  apply readWord_congr
  intro i hi
  exact if_neg (by omega)

theorem copySlot_of_word_stores (m : ByteMemory) (dst src : Nat) :
    writeWord (writeWord m dst (readWord m src)) (dst + 8) (readWord m (src + 8)) =
      copySlotBytes m dst src := by
  funext q
  unfold writeWord copySlotBytes
  split
  · rename_i high
    rw [if_pos (by omega : dst ≤ q ∧ q < dst + 16)]
    rw [read_word_byte _ _ _ (by omega)]
    congr 1
    omega
  · rename_i notHigh
    split
    · rename_i low
      rw [if_pos (by omega : dst ≤ q ∧ q < dst + 16)]
      exact read_word_byte _ _ _ (by omega)
    · rename_i notLow
      rw [if_neg (by omega : ¬(dst ≤ q ∧ q < dst + 16))]


theorem store_slot_word {load : Load .linuxRV} {c : Invocation} {s : RAMMachine} {off width : Nat}
    (input : Entered registered load c) (live : Tracked c s) (valid : validRequest c)
    (member : off ∈ offsets) (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (imm : BitVec 12) (src base : ScratchGPR) (pointer value : Address) (i part : Nat)
    (listed : expandedAt off = some (width, .STORE (imm, src.index, base.index, 8)))
    (known : ScratchGPR.get s base = some pointer) (data : ScratchGPR.get s src = some value)
    (address : pointer + imm.signExtend 64 = slotPtr c i + BitVec.ofNat 64 part)
    (inside : i < (requestWord c 16).toNat) (half : part = 0 ∨ part = 8) :
    transition load s (siteObs load off width [⟨.write, slotPtr c i + BitVec.ofNat 64 part, 8⟩])
      (wordStoreState load c s off width (8 + 16 * i + part) value) := by
  have loc : slotPtr c i + BitVec.ofNat 64 part = c.list + BitVec.ofNat 64 (8 + 16 * i + part) := by
    simp [slotPtr, BitVec.ofNat_add, BitVec.add_assoc]
  have within : 8 + 16 * i + part + 8 ≤ listBytes (bytes c c.state) (layout load c) := by
    rw [capacity_size load c valid, RangesRemove.listSize]
    omega
  rw [loc]
  exact store_word input live member pc imm src base pointer value (8 + 16 * i + part)
    listed known data (address.trans loc) within (by omega)


def compactRowTrace (load : Load .linuxRV) (c : Invocation) (src dst : Nat) : List Obs :=
  [siteObs load 204 4 [⟨.read, slotPtr c src + 0#64, 8⟩],
   siteObs load 208 4 [⟨.write, slotPtr c dst + 0#64, 8⟩],
   siteObs load 212 4 [⟨.read, slotPtr c src + 8#64, 8⟩],
   siteObs load 216 4 [⟨.write, slotPtr c dst + 8#64, 8⟩]]

set_option maxHeartbeats 4000000 in
theorem compact_row (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (src dst : Nat)
    (input : Entered registered load c) (valid : validRequest c) (live : Tracked c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 204))
    (srcReg : ScratchGPR.get s .a6 = some (slotPtr c src))
    (dstReg : ScratchGPR.get s .a7 = some (slotPtr c dst))
    (ordered : dst ≤ src) (srcInside : src < (requestWord c 16).toNat) :
    ∃ t, Chain (transition load) s (compactRowTrace load c src dst) t ∧
      Tracked c t ∧ t.regs.get? .PC = some (atOffset load.actualEntry 220) ∧
      (∀ r : ScratchGPR, r ≠ .t0 → ScratchGPR.get t r = ScratchGPR.get s r) ∧
      bytes c t = copySlotBytes (bytes c s)
        (RangesRemove.slotAddress c.list.toNat dst) (RangesRemove.slotAddress c.list.toNat src) := by
  let srcAddr := RangesRemove.slotAddress c.list.toNat src
  let dstAddr := RangesRemove.slotAddress c.list.toNat dst
  let low := readWord (bytes c s) (srcAddr + 0)
  let u := advance load s 204 4 .t0 low
  let v := wordStoreState load c u 208 4 (8 + 16 * dst + 0) low
  let high := readWord (bytes c v) (srcAddr + 8)
  let w := advance load v 212 4 .t0 high
  let t := wordStoreState load c w 216 4 (8 + 16 * dst + 8) high
  have dstInside : dst < (requestWord c 16).toNat := by omega
  have within (part : Nat) (bound : part ≤ 8) :
      8 + 16 * dst + part + 8 ≤ listBytes (bytes c c.state) (layout load c) := by
    rw [capacity_size load c valid, RangesRemove.listSize]
    omega
  have step204 : transition load s (siteObs load 204 4 [⟨.read, slotPtr c src + 0#64, 8⟩]) u :=
    read_slot_word input live valid (by decide +kernel) pc 0 .a6 .t0 (slotPtr c src) src 0
      rfl srcReg rfl srcInside (.inl rfl)
  have uLive := advance_live (load := load) live 204 4 .t0 low
  have uDst : ScratchGPR.get u .a7 = some (slotPtr c dst) :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans dstReg
  have step208 : transition load u (siteObs load 208 4 [⟨.write, slotPtr c dst + 0#64, 8⟩]) v :=
    store_slot_word input uLive valid (by decide +kernel) (advance_pc _ _ _ _ _ _) 0 .t0 .a7
      (slotPtr c dst) low dst 0 rfl uDst (advance_reg _ _ _ _ _ _) rfl dstInside (.inl rfl)
  have vLive := word_store_live input.1 uLive 208 4 _ low (within 0 (by decide))
  have vSrc : ScratchGPR.get v .a6 = some (slotPtr c src) :=
    (word_store_reg _ _ _ _ _ _ _ _).trans
      ((advance_other _ _ _ _ _ _ _ (by decide)).trans srcReg)
  have step212 : transition load v (siteObs load 212 4 [⟨.read, slotPtr c src + 8#64, 8⟩]) w :=
    read_slot_word input vLive valid (by decide +kernel) (word_store_pc _ _ _ _ _ _ _) 8 .a6 .t0
      (slotPtr c src) src 8 rfl vSrc rfl srcInside (.inr rfl)
  have wLive := advance_live (load := load) vLive 212 4 .t0 high
  have wDst : ScratchGPR.get w .a7 = some (slotPtr c dst) :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans ((word_store_reg _ _ _ _ _ _ _ _).trans uDst)
  have step216 : transition load w (siteObs load 216 4 [⟨.write, slotPtr c dst + 8#64, 8⟩]) t :=
    store_slot_word input wLive valid (by decide +kernel) (advance_pc _ _ _ _ _ _) 8 .t0 .a7
      (slotPtr c dst) high dst 8 rfl wDst (advance_reg _ _ _ _ _ _) rfl dstInside (.inr rfl)
  refine ⟨t, .next step204 (.next step208 (.next step212 (.next step216 (.nil _)))),
    word_store_live input.1 wLive 216 4 _ high (within 8 (by decide)),
    word_store_pc _ _ _ _ _ _ _, ?_, ?_⟩
  · intro r nr
    dsimp only [t, w, v, u]
    rw [word_store_reg, advance_other _ _ _ _ _ _ _ nr, word_store_reg,
      advance_other _ _ _ _ _ _ _ nr]
  · have loc0 : c.list.toNat + (8 + 16 * dst + 0) = dstAddr := by
      dsimp only [dstAddr, RangesRemove.slotAddress]
      omega
    have loc8 : c.list.toNat + (8 + 16 * dst + 8) = dstAddr + 8 := by
      dsimp only [dstAddr, RangesRemove.slotAddress]
      omega
    have bytesV : bytes c v = writeWord (bytes c s) dstAddr low := by
      dsimp only [v, u]
      rw [word_store_bytes input 208 4 (8 + 16 * dst + 0) low (within 0 (by decide)), advance_data, loc0]
    have sameHigh : high = readWord (bytes c s) (srcAddr + 8) := by
      dsimp only [high]
      rw [bytesV]
      apply readWord_after_disjoint_write
      left
      dsimp only [srcAddr, dstAddr, RangesRemove.slotAddress]
      omega
    dsimp only [t, w]
    rw [word_store_bytes input 216 4 _ _ (within 8 (by decide)), advance_data,
      bytesV, loc8, sameHigh]
    exact copySlot_of_word_stores _ _ _


def insertRowTrace (load : Load .linuxRV) (c : Invocation) (src : Nat) : List Obs :=
  [siteObs load 124 4 [⟨.read, slotPtr c src + 0#64, 8⟩],
   siteObs load 128 4 [⟨.read, slotPtr c src + 8#64, 8⟩],
   siteObs load 132 4 [⟨.write, slotPtr c src.succ + 0#64, 8⟩],
   siteObs load 136 4 [⟨.write, slotPtr c src.succ + 8#64, 8⟩]]

set_option maxHeartbeats 4000000 in
theorem insert_row (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (src : Nat)
    (input : Entered registered load c) (valid : validRequest c) (live : Tracked c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 124))
    (srcReg : ScratchGPR.get s .a6 = some (slotPtr c src))
    (dstInside : src.succ < (requestWord c 16).toNat) :
    ∃ t, Chain (transition load) s (insertRowTrace load c src) t ∧
      Tracked c t ∧ t.regs.get? .PC = some (atOffset load.actualEntry 140) ∧
      (∀ r : ScratchGPR, r ≠ .t0 → r ≠ .a7 → ScratchGPR.get t r = ScratchGPR.get s r) ∧
      bytes c t = copySlotBytes (bytes c s)
        (RangesRemove.slotAddress c.list.toNat src.succ) (RangesRemove.slotAddress c.list.toNat src) := by
  let dst := src.succ
  let srcAddr := RangesRemove.slotAddress c.list.toNat src
  let dstAddr := RangesRemove.slotAddress c.list.toNat dst
  let low := readWord (bytes c s) (srcAddr + 0)
  let high := readWord (bytes c s) (srcAddr + 8)
  let u := advance load s 124 4 .a7 low
  let v := advance load u 128 4 .t0 high
  let w := wordStoreState load c v 132 4 (8 + 16 * dst + 0) low
  let t := wordStoreState load c w 136 4 (8 + 16 * dst + 8) high
  have srcInside : src < (requestWord c 16).toNat := by omega
  have within (part : Nat) (bound : part ≤ 8) :
      8 + 16 * dst + part + 8 ≤ listBytes (bytes c c.state) (layout load c) := by
    rw [capacity_size load c valid, RangesRemove.listSize]
    dsimp only [dst] at *
    omega
  have step124 : transition load s (siteObs load 124 4 [⟨.read, slotPtr c src + 0#64, 8⟩]) u :=
    read_slot_word input live valid (by decide +kernel) pc 0 .a6 .a7 (slotPtr c src) src 0
      rfl srcReg rfl srcInside (.inl rfl)
  have uLive := advance_live (load := load) live 124 4 .a7 low
  have uSrc : ScratchGPR.get u .a6 = some (slotPtr c src) :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans srcReg
  have step128 : transition load u (siteObs load 128 4 [⟨.read, slotPtr c src + 8#64, 8⟩]) v := by
    have fetched := read_slot_word input uLive valid (by decide +kernel : 128 ∈ offsets)
      (advance_pc load s 124 4 .a7 low) 8 .a6 .t0 (slotPtr c src) src 8 rfl uSrc rfl srcInside (.inr rfl)
    rw [advance_data] at fetched
    exact fetched
  have vLive := advance_live (load := load) uLive 128 4 .t0 high
  have vSrc : ScratchGPR.get v .a6 = some (slotPtr c src) :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans uSrc
  have vLow : ScratchGPR.get v .a7 = some low :=
    (advance_other _ _ _ _ _ _ _ (by decide)).trans (advance_reg _ _ _ _ _ _)
  have loc0 : slotPtr c src + (16 : BitVec 12).signExtend 64 = slotPtr c dst + BitVec.ofNat 64 0 := by
    change slotPtr c src + 16#64 = slotPtr c dst + 0#64
    rw [BitVec.add_zero]
    exact slot_advance c src
  have loc8 : slotPtr c src + (24 : BitVec 12).signExtend 64 = slotPtr c dst + BitVec.ofNat 64 8 := by
    change slotPtr c src + (16#64 + 8#64) = slotPtr c dst + 8#64
    rw [← BitVec.add_assoc, slot_advance]
  have step132 : transition load v (siteObs load 132 4 [⟨.write, slotPtr c dst + 0#64, 8⟩]) w :=
    store_slot_word input vLive valid (by decide +kernel) (advance_pc _ _ _ _ _ _) 16 .a7 .a6
      (slotPtr c src) low dst 0 rfl vSrc vLow loc0 dstInside (.inl rfl)
  have wLive := word_store_live input.1 vLive 132 4 _ low (within 0 (by decide))
  have wSrc : ScratchGPR.get w .a6 = some (slotPtr c src) :=
    (word_store_reg _ _ _ _ _ _ _ _).trans vSrc
  have wHigh : ScratchGPR.get w .t0 = some high :=
    (word_store_reg _ _ _ _ _ _ _ _).trans (advance_reg _ _ _ _ _ _)
  have step136 : transition load w (siteObs load 136 4 [⟨.write, slotPtr c dst + 8#64, 8⟩]) t :=
    store_slot_word input wLive valid (by decide +kernel) (word_store_pc _ _ _ _ _ _ _) 24 .t0 .a6
      (slotPtr c src) high dst 8 rfl wSrc wHigh loc8 dstInside (.inr rfl)
  refine ⟨t, .next step124 (.next step128 (.next step132 (.next step136 (.nil _)))),
    word_store_live input.1 wLive 136 4 _ high (within 8 (by decide)),
    word_store_pc _ _ _ _ _ _ _, ?_, ?_⟩
  · intro r nt n7
    dsimp only [t, w, v, u]
    rw [word_store_reg, word_store_reg, advance_other _ _ _ _ _ _ _ nt,
      advance_other _ _ _ _ _ _ _ n7]
  · have nat0 : c.list.toNat + (8 + 16 * dst + 0) = dstAddr := by
      dsimp only [dstAddr, RangesRemove.slotAddress]
      omega
    have nat8 : c.list.toNat + (8 + 16 * dst + 8) = dstAddr + 8 := by
      dsimp only [dstAddr, RangesRemove.slotAddress]
      omega
    dsimp only [t, w, v, u]
    rw [word_store_bytes input 136 4 _ _ (within 8 (by decide)),
      word_store_bytes input 132 4 (8 + 16 * dst + 0) low (within 0 (by decide)),
      advance_data, advance_data, nat0, nat8]
    exact copySlot_of_word_stores _ _ _

end Quic.RangesAdd.RISCV64
