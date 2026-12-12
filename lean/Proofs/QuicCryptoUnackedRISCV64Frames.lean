import Proofs.QuicCryptoUnackedRISCV64FrameHead
import Proofs.QuicCryptoUnackedReference

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


def offsetTrace (base : Baseline.Address) (b : Layout) (j i : Nat) : List Access :=
  [readAt base 100 2 (packedPtr b j i), plain base 102 2, plain base 104 2,
    plain base 106 4, plain base 110 4, plain base 114 2, plain base 116 2, plain base 118 2]

def frameTail (base : Baseline.Address) : List Access :=
  [plain base 120 2, plain base 122 2, plain base 124 2]

def framesTrace (base : Baseline.Address) (b : Layout) (j : Nat) : Nat → List Bool → List Access
  | _, [] => frameCheck base
  | i, crypto :: more => frameCheck base ++ kindTrace base b j i ++
    (if crypto then offsetTrace base b j i else []) ++ frameTail base ++ framesTrace base b j (i+1) more

theorem packedShift (p : UInt64) : p.toBitVec <<< 16 >>> 16 = (Frame.offset ⟨1,p⟩).toBitVec := by
  rw [← packed_mask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (0xffffffffffff : BitVec 64).getLsbD i = decide (i < 48) := by
    change Nat.testBit (2^48 - 1) i = _
    rw [Nat.testBit_two_pow_sub_one]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, mask]
  have cmp : (16 + i < 64) ↔ i < 48 := by omega
  simp [cmp, show 16 + i - 16 = i by omega, show ¬ 16 + i < 16 by omega, Bool.and_comm]

def selectMask (a b : Baseline.Address) : Baseline.Address :=
  b ^^^ ((a ^^^ b) &&& (0 - (if a.toNat < b.toNat then 1 else 0)))

theorem selectMin (best : UInt64) (f : Frame) (crypto : f.kind = 1) :
    selectMask f.offset.toBitVec best.toBitVec = (frameMin best f).toBitVec := by
  simp only [selectMask, frameMin, crypto, BEq.rfl, if_true, UInt64.toNat_toBitVec]
  change _ = (if best ≤ f.offset then best else f.offset).toBitVec
  by_cases lt : f.offset.toNat < best.toNat
  · have least : ¬ best ≤ f.offset := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    rw [if_pos lt, if_neg least]
    change best.toBitVec ^^^ ((f.offset.toBitVec ^^^ best.toBitVec) &&&
      BitVec.allOnes 64) = f.offset.toBitVec
    rw [BitVec.and_allOnes, BitVec.xor_comm f.offset.toBitVec, ← BitVec.xor_assoc]
    simp
  · have least : best ≤ f.offset := by exact UInt64.le_iff_toNat_le.mpr (by omega)
    rw [if_neg lt, if_pos least]
    simp

theorem offsetStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n i remaining : Nat} {best : UInt64}
    (row : j < s.layout.count) (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (ix : i < (s.layout.record s.slots j).frames.length)
    (crypto : ((s.layout.record s.slots j).frames[i]).kind = 1)
    (h : FrameRegs s l m 100 j n i remaining best) :
    ∃ t, Executes (offsetTrace l.actualEntry s.layout j i) m t ∧
      FrameRegs s l t 120 j n i remaining (frameMin best ((s.layout.record s.slots j).frames[i])) := by
  let b := s.layout
  let f := (b.record s.slots j).frames[i]
  have lim := e.wellFormed.frameLimit j row live space
  have positive : 0 < b.count := Nat.zero_lt_of_lt row
  have slotAlign : (b.slot j).toNat % 8 = 0 := by
    unfold Layout.slot
    apply data_mod8 _ _ (data_mod8 _ _ e.wellFormed.stateAligned (e.wellFormed.ringAligned positive))
    unfold recordSize
    omega
  have addr : framePtr b j i + 8 = packedPtr b j i := by
    have eq : frameOffset i + 8 = packedOffset i := by unfold frameOffset packedOffset; omega
    unfold framePtr packedPtr
    rw [← eq]
    exact address_add (b.slot j) (frameOffset i) 8
  have region : fits b.stateRegion (packedPtr b j i) 8 :=
    fit_slot e.wellFormed row (off := packedOffset i) (width := 8) (by decide) (by
      unfold packedOffset recordSize
      change (b.record s.slots j).frames.length ≤ 6 at lim
      have iSmall : i < (b.record s.slots j).frames.length := ix
      omega)
  have align : (packedPtr b j i).toNat % 8 = 0 := by
    apply data_mod8 _ _ slotAlign
    unfold packedOffset
    omega
  obtain ⟨a, w100, u100⟩ := load100 e h.ring.frame h.ring.pc h.ring.mem h.ptr addr (.inl region) align
  have packed : Holds a .x11 f.offsetAndLength.toBitVec := by
    have reads : readWord (byte s) (packedPtr b j i) = f.offsetAndLength.toBitVec :=
      e.layout.packed j row live space i ix crypto
    exact reads ▸ u100.value
  have r100 := h.ring.updateSame u100 (by decide)
  obtain ⟨a, w102, u102⟩ := alu102 e r100.frame r100.pc packed
  have r102 := r100.updateSame u102 (by decide)
  obtain ⟨a, w104, u104⟩ := alu104 e r102.frame r102.pc u102.value
  have offset : Holds a .x11 f.offset.toBitVec := by
    have eq : f.offsetAndLength.toBitVec <<< 16 >>> 16 = f.offset.toBitVec := packedShift _
    exact eq ▸ u104.value
  have r104 := r102.updateSame u104 (by decide)
  obtain ⟨a, w106, u106⟩ := alu106 e r104.frame r104.pc offset r104.best
  have r106 := r104.updateSame u106 (by decide)
  obtain ⟨a, w110, u110⟩ := alu110 e r106.frame r106.pc u106.value
  have r110 := r106.updateSame u110 (by decide)
  have candidate := u110.keep (u106.keep offset (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  obtain ⟨a, w114, u114⟩ := alu114 e r110.frame r110.pc candidate r110.best
  have r114 := r110.updateSame u114 (by decide)
  obtain ⟨a, w116, u116⟩ := alu116 e r114.frame r114.pc u114.value
    (u114.keep u110.value (by decide) (by decide) (by decide))
  have r116 := r114.updateSame u116 (by decide)
  obtain ⟨t, w118, u118⟩ := alu118 e r116.frame r116.pc r116.best u116.value
  have value : Holds t .x15 (frameMin best f).toBitVec := selectMin best f crypto ▸ u118.value
  have r118 := r116.update u118 (by decide) value
  have final13 := u118.keep (u116.keep (u114.keep (u110.keep (u106.keep (u104.keep (u102.keep (u100.keep (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have final7 := u118.keep (u116.keep (u114.keep (u110.keep (u106.keep (u104.keep (u102.keep (u100.keep (h.frames) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  refine ⟨t, ?_, r118, final13, final7⟩
  simpa only [offsetTrace, List.singleton_append, List.cons_append, List.nil_append] using
    append w100 (append w102 (append w104 (append w106 (append w110 (append w114 (append w116 w118))))))

theorem nextFrame {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    {j n i remaining : Nat} {best : UInt64}
    (h : FrameRegs s l m 120 j n i (remaining+1) best) :
    ∃ t, Executes (frameTail l.actualEntry) m t ∧ FrameRegs s l t 86 j n (i+1) remaining best := by
  obtain ⟨a, wa, ua⟩ := alu120 e h.ring.frame h.ring.pc h.ptr
  have ra := h.ring.updateSame ua (by decide)
  have ptr : Holds a .x13 (framePtr s.layout j (i+1)) := by
    have eq : frameOffset i + 16 = frameOffset (i+1) := by unfold frameOffset; omega
    have add : framePtr s.layout j i + 16 = framePtr s.layout j (i+1) := by
      unfold framePtr
      rw [← eq]
      exact address_add (s.layout.slot j) (frameOffset i) 16
    exact add ▸ ua.value
  obtain ⟨b, wb, ub⟩ := alu122 e ra.frame ra.pc (ua.keep h.frames (by decide) (by decide) (by decide))
  have rb := ra.updateSame ub (by decide)
  have count : Holds b .x7 (BitVec.ofNat 64 remaining) := by
    have eq : BitVec.ofNat 64 (remaining+1) + (-1 : BitVec 64) = BitVec.ofNat 64 remaining := by
      rw [BitVec.ofNat_add]
      bv_omega
    exact eq ▸ ub.value
  obtain ⟨t, wt, ut⟩ := back124 e rb.frame rb.pc
  exact ⟨t, append wa (append wb wt), rb.transfer ut,
    ut.keep (ub.keep ptr (by decide) (by decide) (by decide)) (by decide) (by decide),
    ut.keep count (by decide) (by decide)⟩

theorem scanFrames {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {j n : Nat} (row : j < s.layout.count) (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (rest : List Frame) {i : Nat} (suffix : (s.layout.record s.slots j).frames.drop i = rest)
    {m : RAMMachine} {best : UInt64} (h : FrameRegs s l m 86 j n i rest.length best) :
    ∃ t, Executes (framesTrace l.actualEntry s.layout j i (rest.map fun f => f.kind == 1)) m t ∧
      RingRegs s l t 126 j n (rest.foldl frameMin best) := by
  have lim := e.wellFormed.frameLimit j row live space
  change (s.layout.record s.slots j).frames.length ≤ 6 at lim
  induction rest generalizing i m best with
  | nil =>
    obtain ⟨t, w, u⟩ := frameCheckStep e (by decide) h
    exact ⟨t, w, u.ring⟩
  | cons f rest ih =>
    have len := congrArg List.length suffix
    rw [List.length_drop, List.length_cons] at len
    have ix : i < (s.layout.record s.slots j).frames.length := by omega
    rw [List.drop_eq_getElem_cons ix] at suffix
    obtain ⟨rfl, tail⟩ := List.cons.inj suffix
    obtain ⟨a, wa, ra⟩ := frameCheckStep e (by simp; omega) h
    obtain ⟨b, wb, rb⟩ := kindStep e row live space ix ra
    by_cases crypto : ((s.layout.record s.slots j).frames[i]).kind = 1
    · have at100 : FrameRegs s l b 100 j n i (rest.length+1) best := by simpa only [crypto, if_true] using rb
      obtain ⟨c, wc, rc⟩ := offsetStep e row live space ix crypto at100
      obtain ⟨d, wd, rd⟩ := nextFrame e rc
      obtain ⟨t, wt, rt⟩ := ih tail rd
      refine ⟨t, ?_, rt⟩
      simpa [framesTrace, crypto, List.append_assoc] using append wa (append wb (append wc (append wd wt)))
    · have bestEq : frameMin best ((s.layout.record s.slots j).frames[i]) = best := by simp [frameMin, crypto]
      have at120 : FrameRegs s l b 120 j n i (rest.length+1) best := by simpa only [crypto, if_false] using rb
      obtain ⟨d, wd, rd⟩ := nextFrame e at120
      obtain ⟨t, wt, rt⟩ := ih tail rd
      refine ⟨t, ?_, ?_⟩
      · simpa [framesTrace, crypto, List.append_assoc] using append wa (append wb (append wd wt))
      · simpa only [List.foldl_cons, bestEq] using rt

end Quic.CryptoUnacked.RISCV64
