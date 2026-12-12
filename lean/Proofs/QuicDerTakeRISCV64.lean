import Proofs.QuicDerTakeRISCV64Walk

set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerTake.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.DerNext (Content byte lengthField)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
private theorem signedByte (a : BitVec 8) : (UInt8.ofBitVec a).toNat = a.toNat := rfl

private theorem sum2 (a : BitVec 8) : (2 + a.toNat) % 18446744073709551616 = 2 + a.toNat :=
  Nat.mod_eq_of_lt (by have := a.isLt; omega)

private theorem sum3 (a : BitVec 8) : (3 + a.toNat) % 18446744073709551616 = 3 + a.toNat :=
  Nat.mod_eq_of_lt (by have := a.isLt; omega)

private theorem sumLong (a b : BitVec 8) :
    (4 + (256 * a.toNat + b.toNat) % 18446744073709551616) % 18446744073709551616 =
      4 + (256 * a.toNat + b.toNat) := by
  have := a.isLt
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem sum4 (a b : BitVec 8) :
    (4 + (256 * a.toNat + b.toNat)) % 18446744073709551616 =
      4 + (256 * a.toNat + b.toNat) :=
  Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega)

private theorem wordOfByte (a : BitVec 8) : BitVec.ofNat 64 a.toNat = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private def outcomeOf (value : Option Content) :
    BitVec 64 × Option (BitVec 64 × BitVec 64 × BitVec 64) :=
  match value with
  | none => (2, none)
  | some content => (0, some (BitVec.ofNat 64 content.tag.toNat,
      BitVec.ofNat 64 content.start, BitVec.ofNat 64 content.stop))

private theorem resultEq (p : Public) :
    results p = outcomeOf (bounded ⟨p.bytes.toArray⟩ p.expectedTag) := by
  unfold results outcome outcomeOf
  rw [reference_correct]
  rfl


private def specMemory (p : Public) (s : Guest) :=
  match (results p).2 with
  | none => s.machine.mem
  | some (tag, start, stop) =>
    let phys := s.physicalAt s.output
    (patchWord (patchWord (patchWord s.machine phys tag) (address phys 8) start)
      (address phys 16) stop).mem

private theorem next (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem byteNat (a : BitVec 8) : (a.setWidth 64).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := a.isLt; omega)

private theorem tagNat (a : BitVec 8) :
    (a.setWidth 64 &&& 31#64).toNat = a.toNat % 32 := by
  simp only [BitVec.toNat_and, byteNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 5

private theorem bigEndian (hi lo : BitVec 8) :
    ((hi.setWidth 64 <<< 8) ||| lo.setWidth 64) =
      256#64 * hi.setWidth 64 + lo.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have hiBound := hi.isLt
  have loBound := lo.isLt
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, byteNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by simp [Nat.shiftLeft_eq]; omega : hi.toNat <<< 8 < 18446744073709551616),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : lo.toNat < 2^8), Nat.shiftLeft_eq]
  omega

private theorem modelWalk {l s} (h : Loaded l s) :
    ∃ t, Executes (trace (key l s)) s.machine t ∧
      t.regs.get? .PC = some (callReturn l) ∧
      t.regs.get? .x10 = some (results (key l s)).1 ∧
      ProtectedFrame s.footprint s.machine t ∧
      t.mem = specMemory (key l s) s := by
  let p := key l s
  let n := mappedBytes s.mapping s.countPointer 8
  let x := fun j => s.mapping.byteAt (address s.span j)
  let bytes : ByteArray := ⟨p.bytes.toArray⟩
  have size : bytes.size = n.toNat := by
    simp [bytes, p, key, ByteArray.size, slice_length, n, Guest.count]
  have get (j : Nat) (hj : j < n.toNat) : byte bytes j = UInt8.ofBitVec (x j) :=
    slice_get _ _ _ _ hj
  let wanted := mappedBytes s.mapping s.tagPointer 8
  have wantedNat : p.expectedTag.toNat = wanted.toNat := rfl
  have routeOutput (value : Option Content) (r : DerNext.bounded bytes = value) :
      results p = outcomeOf (value.bind fun c => if c.tag.toNat = wanted.toNat then some c else none) := by
    rw [resultEq]
    change outcomeOf (DerNext.bounded bytes >>= _) = _
    rw [r]
    rfl
  have byteZero (a : BitVec 8) : UInt8.ofBitVec a = 0 ↔ a.toNat = 0 := by
    rw [← UInt8.toNat_inj]
    rfl
  change ∃ t, Executes ((traceSites (route bytes p.expectedTag)).map (observedAt p)) s.machine t ∧
      t.regs.get? .PC = some (callReturn l) ∧ t.regs.get? .x10 = some (results p).1 ∧
      ProtectedFrame s.footprint s.machine t ∧ t.mem = specMemory p s
  let saved := advance s.machine .x6 s.output (address l.actualEntry 4)
  let counted := advance saved .x13 n (address l.actualEntry 8)
  let a0 := advance counted .x12 s.output (address l.actualEntry 12)
  have save : Executes [event l.actualEntry 0] s.machine saved := by
    have atEntry : s.machine.regs.get? .PC = some (address l.actualEntry 0) := by
      simpa [address] using h.atPC
    have value : (rX_bits (r 13)).run (put s.machine .nextPC (address l.actualEntry 4)) =
        .ok s.output (put s.machine .nextPC (address l.actualEntry 4)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x13 _ (inStage s.machine _ _ _ (by decide) h.atOutput)]
    have run := stepAdd h .saveOutput rfl (frame_refl _ _) atEntry s.output value
    change Executes [event l.actualEntry 0] s.machine (advance s.machine .x6
      (s.output + sign_extend (m := 64) (0#12)) (address l.actualEntry 4)) at run
    rw [show sign_extend (m := 64) (0#12) = 0#64 by decide, BitVec.add_zero] at run
    exact run
  have fs := frameAdvance s.footprint s.machine .x6 s.output (address l.actualEntry 4) (by simp [ScratchRegister])
  have readCount : Executes [readAt l.actualEntry 4 s.countPointer 8] saved counted := by
    apply stepLengthLoad h fs (read_put _ _ _)
    simpa [saved, advance, put, Std.ExtDHashMap.get?_insert] using h.atCount
  have fc := frame_trans fs (frameAdvance s.footprint saved .x13 n (address l.actualEntry 8) (by simp [ScratchRegister]))
  have install : Executes [event l.actualEntry 8] counted a0 := by
    have readSaved : counted.regs.get? .x6 = some s.output := by
      simp [counted, saved, advance, put, Std.ExtDHashMap.get?_insert]
    have value : (rX_bits (r 6)).run (put counted .nextPC (address l.actualEntry 12)) =
        .ok s.output (put counted .nextPC (address l.actualEntry 12)) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x6 _ (inStage counted _ _ _ (by decide) readSaved)]
    have run := stepAdd h .installOutput rfl fc (read_put _ _ _) s.output value
    change Executes [event l.actualEntry 8] counted (advance counted .x12
      (s.output + sign_extend (m := 64) (0#12)) (address l.actualEntry 12)) at run
    rw [show sign_extend (m := 64) (0#12) = 0#64 by decide, BitVec.add_zero] at run
    exact run
  have e0 := save.append (readCount.append install)
  have f0 : ProtectedFrame s.footprint s.machine a0 :=
    frame_trans fc (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  let a4 := advance a0 .x17 2 (address l.actualEntry 16)
  have e4 : Executes [event l.actualEntry 12] a0 a4 :=
    stepAdd h .minHeader rfl f0 (read_put _ _ _) 0 rfl
  have f4 := frame_trans f0 (frameAdvance s.footprint a0 .x17 2 (address l.actualEntry 16) (by simp [ScratchRegister]))
  by_cases small : n.toNat < 2
  ·
    let a8 := setPCs a4 (address l.actualEntry 168)
    have e8 : Executes [event l.actualEntry 16] a4 a8 := by
      let staged := put a4 .nextPC (address l.actualEntry 20)
      have ra : (rX_bits (r 17)).run staged = .ok (2#64) staged := by
        have read : a4.regs.get? .x17 = some (2#64) := by simp [a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read staged .x17 _ (inStage a4 _ _ _ (by decide) read)]
      have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
        have read : a4.regs.get? .x13 = some (n) := by simp [a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read staged .x13 _ (inStage a4 _ _ _ (by decide) read)]
      have chosen : condition .BLTU (n) (2#64) = true := by
        simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
        simp [small] <;> omega
      have run := stepBranch h f4 (i := 16) (target := 168) (a := 17) (b := 13)
        (delta := 152) (by decide) (read_put _ _ _) rfl (by decide)
        (next _ 16 152) (2#64) (n) ra rb true chosen
      exact run
    have f8 := frame_trans f4 (frameSetPCs s.footprint a4 (address l.actualEntry 168))
    have routeEq : route bytes p.expectedTag = .emptyHeader := by simp [route, size, small]
    have res : DerNext.bounded bytes = none := by simp [DerNext.bounded, size, small]
    have result := routeOutput _ res
    obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f8 (read_put _ _ _)
    refine ⟨last, ?_, ret, ?_, frame, ?_⟩
    · rw [routeEq]
      exact e0.append (e4.append (e8.append (tail)))
    · simpa [result, outcomeOf] using status
    · have initial : a8.mem = s.machine.mem := rfl
      rw [mem]
      simpa [specMemory, result, outcomeOf] using initial
  ·
    let a8 := setPCs a4 (address l.actualEntry 20)
    have e8 : Executes [event l.actualEntry 16] a4 a8 := by
      let staged := put a4 .nextPC (address l.actualEntry 20)
      have ra : (rX_bits (r 17)).run staged = .ok (2#64) staged := by
        have read : a4.regs.get? .x17 = some (2#64) := by simp [a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read staged .x17 _ (inStage a4 _ _ _ (by decide) read)]
      have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
        have read : a4.regs.get? .x13 = some (n) := by simp [a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read staged .x13 _ (inStage a4 _ _ _ (by decide) read)]
      have chosen : condition .BLTU (n) (2#64) = false := by
        simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
        simp [small] <;> omega
      have run := stepBranch h f4 (i := 16) (target := 168) (a := 17) (b := 13)
        (delta := 152) (by decide) (read_put _ _ _) rfl (by decide)
        (next _ 16 152) (2#64) (n) ra rb false chosen
      exact run
    have f8 := frame_trans f4 (frameSetPCs s.footprint a4 (address l.actualEntry 20))
    have get0 := get 0 (by omega)
    have get1 := get 1 (by omega)
    let a12 := advance a8 .x14 ((x 0).setWidth 64) (address l.actualEntry 24)
    have e12 : Executes [readAt l.actualEntry 20 (address s.span 0) 1] a8 a12 := by
      have readSpan : 0 < s.count := by change 0 < n.toNat; omega
      apply stepByte0At12 h readSpan f8 (read_put _ _ _)
      simpa [a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
    have f12 := frame_trans f8 (frameAdvance s.footprint a8 .x14 ((x 0).setWidth 64) (address l.actualEntry 24) (by simp [ScratchRegister]))
    by_cases zero : (x 0).toNat = 0
    ·
      let a16 := setPCs a12 (address l.actualEntry 168)
      have e16 : Executes [event l.actualEntry 24] a12 a16 := by
        let staged := put a12 .nextPC (address l.actualEntry 28)
        have ra : (rX_bits (r 0)).run staged = .ok (0#64) staged := rfl
        have rb : (rX_bits (r 14)).run staged = .ok ((x 0).setWidth 64) staged := by
          have read : a12.regs.get? .x14 = some ((x 0).setWidth 64) := by simp [a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read staged .x14 _ (inStage a12 _ _ _ (by decide) read)]
        have chosen : condition .BEQ ((x 0).setWidth 64) (0#64) = true := by
          simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
          simp [small, zero] <;> omega
        have run := stepBranch h f12 (i := 24) (target := 168) (a := 0) (b := 14)
          (delta := 144) (by decide) (read_put _ _ _) rfl (by decide)
          (next _ 24 144) (0#64) ((x 0).setWidth 64) ra rb true chosen
        exact run
      have f16 := frame_trans f12 (frameSetPCs s.footprint a12 (address l.actualEntry 168))
      have routeEq : route bytes p.expectedTag = .zeroTag := by simp [route, small, zero, size, signedByte, byteZero, get0, get1]
      have res : DerNext.bounded bytes = none := by
        simp [DerNext.bounded, lengthField, small, zero, size, signedByte, byteZero, get0, get1]
      have result := routeOutput _ res
      obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f16 (read_put _ _ _)
      refine ⟨last, ?_, ret, ?_, frame, ?_⟩
      · rw [routeEq]
        exact e0.append (e4.append (e8.append (e12.append (e16.append (tail)))))
      · simpa [result, outcomeOf] using status
      · have initial : a16.mem = s.machine.mem := rfl
        rw [mem]
        simpa [specMemory, result, outcomeOf] using initial
    ·
      let a16 := setPCs a12 (address l.actualEntry 28)
      have e16 : Executes [event l.actualEntry 24] a12 a16 := by
        let staged := put a12 .nextPC (address l.actualEntry 28)
        have ra : (rX_bits (r 0)).run staged = .ok (0#64) staged := rfl
        have rb : (rX_bits (r 14)).run staged = .ok ((x 0).setWidth 64) staged := by
          have read : a12.regs.get? .x14 = some ((x 0).setWidth 64) := by simp [a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read staged .x14 _ (inStage a12 _ _ _ (by decide) read)]
        have chosen : condition .BEQ ((x 0).setWidth 64) (0#64) = false := by
          simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
          simp [small, zero] <;> omega
        have run := stepBranch h f12 (i := 24) (target := 168) (a := 0) (b := 14)
          (delta := 144) (by decide) (read_put _ _ _) rfl (by decide)
          (next _ 24 144) (0#64) ((x 0).setWidth 64) ra rb false chosen
        exact run
      have f16 := frame_trans f12 (frameSetPCs s.footprint a12 (address l.actualEntry 28))
      let a20 := advance a16 .x17 ((x 0).setWidth 64 &&& 31#64) (address l.actualEntry 32)
      have e20 : Executes [event l.actualEntry 28] a16 a20 := by
        apply stepTagMask h f16 (read_put _ _ _) ((x 0).setWidth 64)
        all_goals simp [a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
      have f20 := frame_trans f16 (frameAdvance s.footprint a16 .x17 ((x 0).setWidth 64 &&& 31#64) (address l.actualEntry 32) (by simp [ScratchRegister]))
      let a24 := advance a20 .x16 31 (address l.actualEntry 36)
      have e24 : Executes [event l.actualEntry 32] a20 a24 :=
        stepAdd h .tagMask rfl f20 (read_put _ _ _) 0 rfl
      have f24 := frame_trans f20 (frameAdvance s.footprint a20 .x16 31 (address l.actualEntry 36) (by simp [ScratchRegister]))
      by_cases high : (x 0).toNat % 32 = 31
      ·
        let a28 := setPCs a24 (address l.actualEntry 168)
        have e28 : Executes [event l.actualEntry 36] a24 a28 := by
          let staged := put a24 .nextPC (address l.actualEntry 40)
          have ra : (rX_bits (r 16)).run staged = .ok (31#64) staged := by
            have read : a24.regs.get? .x16 = some (31#64) := by simp [a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read staged .x16 _ (inStage a24 _ _ _ (by decide) read)]
          have rb : (rX_bits (r 17)).run staged = .ok ((x 0).setWidth 64 &&& 31#64) staged := by
            have read : a24.regs.get? .x17 = some ((x 0).setWidth 64 &&& 31#64) := by simp [a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read staged .x17 _ (inStage a24 _ _ _ (by decide) read)]
          have chosen : condition .BEQ ((x 0).setWidth 64 &&& 31#64) (31#64) = true := by
            simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
            simp [small, zero, high] <;> omega
          have run := stepBranch h f24 (i := 36) (target := 168) (a := 16) (b := 17)
            (delta := 132) (by decide) (read_put _ _ _) rfl (by decide)
            (next _ 36 132) (31#64) ((x 0).setWidth 64 &&& 31#64) ra rb true chosen
          exact run
        have f28 := frame_trans f24 (frameSetPCs s.footprint a24 (address l.actualEntry 168))
        have routeEq : route bytes p.expectedTag = .highTag := by simp [route, small, zero, high, size, signedByte, byteZero, get0, get1]
        have res : DerNext.bounded bytes = none := by
          simp [DerNext.bounded, lengthField, small, zero, high, size, signedByte, byteZero, get0, get1]
        have result := routeOutput _ res
        obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f28 (read_put _ _ _)
        refine ⟨last, ?_, ret, ?_, frame, ?_⟩
        · rw [routeEq]
          exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (tail))))))))
        · simpa [result, outcomeOf] using status
        · have initial : a28.mem = s.machine.mem := rfl
          rw [mem]
          simpa [specMemory, result, outcomeOf] using initial
      ·
        let a28 := setPCs a24 (address l.actualEntry 40)
        have e28 : Executes [event l.actualEntry 36] a24 a28 := by
          let staged := put a24 .nextPC (address l.actualEntry 40)
          have ra : (rX_bits (r 16)).run staged = .ok (31#64) staged := by
            have read : a24.regs.get? .x16 = some (31#64) := by simp [a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read staged .x16 _ (inStage a24 _ _ _ (by decide) read)]
          have rb : (rX_bits (r 17)).run staged = .ok ((x 0).setWidth 64 &&& 31#64) staged := by
            have read : a24.regs.get? .x17 = some ((x 0).setWidth 64 &&& 31#64) := by simp [a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read staged .x17 _ (inStage a24 _ _ _ (by decide) read)]
          have chosen : condition .BEQ ((x 0).setWidth 64 &&& 31#64) (31#64) = false := by
            simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
            simp [small, zero, high] <;> omega
          have run := stepBranch h f24 (i := 36) (target := 168) (a := 16) (b := 17)
            (delta := 132) (by decide) (read_put _ _ _) rfl (by decide)
            (next _ 36 132) (31#64) ((x 0).setWidth 64 &&& 31#64) ra rb false chosen
          exact run
        have f28 := frame_trans f24 (frameSetPCs s.footprint a24 (address l.actualEntry 40))
        let loadedTag := advance a28 .x5 wanted (address l.actualEntry 44)
        have eTag : Executes [readAt l.actualEntry 40 s.tagPointer 8] a28 loadedTag := by
          apply stepExpectedLoad h f28 (read_put _ _ _)
          simpa [a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put,
            Std.ExtDHashMap.get?_insert] using h.atTag
        have fTag := frame_trans f28 (frameAdvance s.footprint a28 .x5 wanted
          (address l.actualEntry 44) (by simp [ScratchRegister]))
        let stagedTag := put loadedTag .nextPC (address l.actualEntry 48)
        have expected : (rX_bits (r 5)).run stagedTag = .ok wanted stagedTag := by
          have read : loadedTag.regs.get? .x5 = some wanted := by
            simp [loadedTag, advance, put, Std.ExtDHashMap.get?_insert]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read stagedTag .x5 _ (inStage loadedTag _ _ _ (by decide) read)]
        have actual : (rX_bits (r 14)).run stagedTag = .ok ((x 0).setWidth 64) stagedTag := by
          have read : loadedTag.regs.get? .x14 = some ((x 0).setWidth 64) := by
            simp [loadedTag, a28, a24, a20, a16, a12, advance, setPCs, put,
              Std.ExtDHashMap.get?_insert]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read stagedTag .x14 _ (inStage loadedTag _ _ _ (by decide) read)]
        by_cases matchesTag : (x 0).toNat = wanted.toNat
        rotate_left
        · let rejected := setPCs loadedTag (address l.actualEntry 168)
          have test : Executes [event l.actualEntry 44] loadedTag rejected := by
            apply stepBranch h fTag (i := 44) (target := 168) (a := 5) (b := 14)
              (delta := 124) (by decide) (read_put _ _ _) rfl (by decide)
              (next _ 44 124) wanted ((x 0).setWidth 64) expected actual true
            simp only [branchNe, byteNat]
            exact decide_eq_true matchesTag
          have fr := frame_trans fTag (frameSetPCs s.footprint loadedTag (address l.actualEntry 168))
          have routeEq : route bytes p.expectedTag = .tagMismatch := by
            simp [route, size, small, zero, high, get0, byteZero, signedByte, wantedNat, matchesTag]
          have result : results p = (2, none) := by
            rw [resultEq, bounded_reject_tag]
            rfl
            change (byte bytes 0).toNat ≠ wanted.toNat
            simpa only [get0, signedByte] using matchesTag
          obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h fr (read_put _ _ _)
          refine ⟨last, ?_, ret, ?_, frame, ?_⟩
          · rw [routeEq]
            exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append
              (e24.append (e28.append (eTag.append (test.append tail)))))))))
          · simpa [result] using status
          · have initial : rejected.mem = s.machine.mem := rfl
            rw [mem]
            simpa [specMemory, result] using initial
        · let afterTag := setPCs loadedTag (address l.actualEntry 48)
          have test : Executes [event l.actualEntry 44] loadedTag afterTag := by
            apply stepBranch h fTag (i := 44) (target := 168) (a := 5) (b := 14)
              (delta := 124) (by decide) (read_put _ _ _) rfl (by decide)
              (next _ 44 124) wanted ((x 0).setWidth 64) expected actual false
            simp only [branchNe, byteNat]
            exact decide_eq_false (not_not_intro matchesTag)
          have fAfterTag := frame_trans fTag (frameSetPCs s.footprint loadedTag (address l.actualEntry 48))
          have tagPrefix := e28.append (eTag.append test)
          let a32 := advance afterTag .x15 ((x 1).setWidth 64) (address l.actualEntry 52)
          have e32 : Executes [readAt l.actualEntry 48 (address s.span 1) 1] afterTag a32 := by
            have readSpan : 1 < s.count := by change 1 < n.toNat; omega
            apply stepByte1At32 h readSpan fAfterTag (read_put _ _ _)
            simpa [afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
          have f32 := frame_trans fAfterTag (frameAdvance s.footprint afterTag .x15 ((x 1).setWidth 64) (address l.actualEntry 52) (by simp [ScratchRegister]))
          let a36 := advance a32 .x16 2 (address l.actualEntry 56)
          have e36 : Executes [event l.actualEntry 52] a32 a36 :=
            stepAdd h .shortStart rfl f32 (read_put _ _ _) 0 rfl
          have f36 := frame_trans f32 (frameAdvance s.footprint a32 .x16 2 (address l.actualEntry 56) (by simp [ScratchRegister]))
          let a40 := advance a36 .x17 128 (address l.actualEntry 60)
          have e40 : Executes [event l.actualEntry 56] a36 a40 :=
            stepAdd h .shortLimit rfl f36 (read_put _ _ _) 0 rfl
          have f40 := frame_trans f36 (frameAdvance s.footprint a36 .x17 128 (address l.actualEntry 60) (by simp [ScratchRegister]))
          by_cases short : (x 1).toNat < 128
          ·
            let a44 := setPCs a40 (address l.actualEntry 140)
            have e44 : Executes [event l.actualEntry 60] a40 a44 := by
              let staged := put a40 .nextPC (address l.actualEntry 64)
              have ra : (rX_bits (r 17)).run staged = .ok (128#64) staged := by
                have read : a40.regs.get? .x17 = some (128#64) := by simp [a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                  run_read staged .x17 _ (inStage a40 _ _ _ (by decide) read)]
              have rb : (rX_bits (r 15)).run staged = .ok ((x 1).setWidth 64) staged := by
                have read : a40.regs.get? .x15 = some ((x 1).setWidth 64) := by simp [a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                  run_read staged .x15 _ (inStage a40 _ _ _ (by decide) read)]
              have chosen : condition .BLTU ((x 1).setWidth 64) (128#64) = true := by
                simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                simp [small, zero, high, short] <;> omega
              have run := stepBranch h f40 (i := 60) (target := 140) (a := 17) (b := 15)
                (delta := 80) (by decide) (read_put _ _ _) rfl (by decide)
                (next _ 60 80) (128#64) ((x 1).setWidth 64) ra rb true chosen
              exact run
            have f44 := frame_trans f40 (frameSetPCs s.footprint a40 (address l.actualEntry 140))
            let a124 := advance a44 .x17 ((2#64) + ((x 1).setWidth 64)) (address l.actualEntry 144)
            have e124 : Executes [event l.actualEntry 140] a44 a124 := by
              apply stepTotal h f44 (read_put _ _ _) (2#64) ((x 1).setWidth 64)
              all_goals simp [a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
            have f124 := frame_trans f44 (frameAdvance s.footprint a44 .x17 ((2#64) + ((x 1).setWidth 64)) (address l.actualEntry 144) (by simp [ScratchRegister]))
            by_cases shortfit : n.toNat < 2 + (x 1).toNat
            ·
              let a128 := setPCs a124 (address l.actualEntry 168)
              have e128 : Executes [event l.actualEntry 144] a124 a128 := by
                let staged := put a124 .nextPC (address l.actualEntry 148)
                have ra : (rX_bits (r 17)).run staged = .ok ((2#64) + ((x 1).setWidth 64)) staged := by
                  have read : a124.regs.get? .x17 = some ((2#64) + ((x 1).setWidth 64)) := by simp [a124, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x17 _ (inStage a124 _ _ _ (by decide) read)]
                have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                  have read : a124.regs.get? .x13 = some (n) := by simp [a124, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x13 _ (inStage a124 _ _ _ (by decide) read)]
                have chosen : condition .BLTU (n) ((2#64) + ((x 1).setWidth 64)) = true := by
                  simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                  simp [small, zero, high, short, shortfit] <;> omega
                have run := stepBranch h f124 (i := 144) (target := 168) (a := 17) (b := 13)
                  (delta := 24) (by decide) (read_put _ _ _) rfl (by decide)
                  (next _ 144 24) ((2#64) + ((x 1).setWidth 64)) (n) ra rb true chosen
                exact run
              have f128 := frame_trans f124 (frameSetPCs s.footprint a124 (address l.actualEntry 168))
              have routeEq : route bytes p.expectedTag = .short false := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_le.mpr shortfit]
              have res : DerNext.bounded bytes = none := by
                simp [DerNext.bounded, lengthField, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_le.mpr shortfit]
              have result := routeOutput _ res
              obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f128 (read_put _ _ _)
              refine ⟨last, ?_, ret, ?_, frame, ?_⟩
              · rw [routeEq]
                exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e124.append (e128.append (tail))))))))))))))
              · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
              · have initial : a128.mem = s.machine.mem := rfl
                rw [mem]
                simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial
            ·
              let a128 := setPCs a124 (address l.actualEntry 148)
              have e128 : Executes [event l.actualEntry 144] a124 a128 := by
                let staged := put a124 .nextPC (address l.actualEntry 148)
                have ra : (rX_bits (r 17)).run staged = .ok ((2#64) + ((x 1).setWidth 64)) staged := by
                  have read : a124.regs.get? .x17 = some ((2#64) + ((x 1).setWidth 64)) := by simp [a124, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x17 _ (inStage a124 _ _ _ (by decide) read)]
                have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                  have read : a124.regs.get? .x13 = some (n) := by simp [a124, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x13 _ (inStage a124 _ _ _ (by decide) read)]
                have chosen : condition .BLTU (n) ((2#64) + ((x 1).setWidth 64)) = false := by
                  simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                  simp [small, zero, high, short, shortfit] <;> omega
                have run := stepBranch h f124 (i := 144) (target := 168) (a := 17) (b := 13)
                  (delta := 24) (by decide) (read_put _ _ _) rfl (by decide)
                  (next _ 144 24) ((2#64) + ((x 1).setWidth 64)) (n) ra rb false chosen
                exact run
              have f128 := frame_trans f124 (frameSetPCs s.footprint a124 (address l.actualEntry 148))
              have routeEq : route bytes p.expectedTag = .short true := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_lt.mp shortfit]
              have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 2, 2 + (x 1).toNat⟩ := by
                simp [DerNext.bounded, lengthField, small, zero, high, short, shortfit, size, signedByte, byteZero, get0, get1, Nat.not_lt.mp shortfit]
              have result := routeOutput _ res
              have ptr : a128.regs.get? .x12 = some s.output := by
                simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
              have tag : a128.regs.get? .x14 = some ((x 0).setWidth 64) := by
                simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
              have start : a128.regs.get? .x16 = some (2#64) := by
                simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
              have stop : a128.regs.get? .x17 = some ((2#64) + ((x 1).setWidth 64)) := by
                simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
              obtain ⟨last, tail, ret, status, frame, mem⟩ := acceptPath h f128 (read_put _ _ _)
                _ _ _ ptr tag start stop
              refine ⟨last, ?_, ret, ?_, frame, ?_⟩
              · rw [routeEq]
                exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e124.append (e128.append (tail))))))))))))))
              · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
              · have initial : a128.mem = s.machine.mem := rfl
                rw [mem]
                simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag, signedByte, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte]
                try simp only [bigEndian]
                apply patchMemory
                apply patchMemory
                exact patchMemory _ _ _ _ initial
          ·
            let a44 := setPCs a40 (address l.actualEntry 64)
            have e44 : Executes [event l.actualEntry 60] a40 a44 := by
              let staged := put a40 .nextPC (address l.actualEntry 64)
              have ra : (rX_bits (r 17)).run staged = .ok (128#64) staged := by
                have read : a40.regs.get? .x17 = some (128#64) := by simp [a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                  run_read staged .x17 _ (inStage a40 _ _ _ (by decide) read)]
              have rb : (rX_bits (r 15)).run staged = .ok ((x 1).setWidth 64) staged := by
                have read : a40.regs.get? .x15 = some ((x 1).setWidth 64) := by simp [a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                  run_read staged .x15 _ (inStage a40 _ _ _ (by decide) read)]
              have chosen : condition .BLTU ((x 1).setWidth 64) (128#64) = false := by
                simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                simp [small, zero, high, short] <;> omega
              have run := stepBranch h f40 (i := 60) (target := 140) (a := 17) (b := 15)
                (delta := 80) (by decide) (read_put _ _ _) rfl (by decide)
                (next _ 60 80) (128#64) ((x 1).setWidth 64) ra rb false chosen
              exact run
            have f44 := frame_trans f40 (frameSetPCs s.footprint a40 (address l.actualEntry 64))
            let a48 := advance a44 .x17 129 (address l.actualEntry 68)
            have e48 : Executes [event l.actualEntry 64] a44 a48 :=
              stepAdd h .longOne rfl f44 (read_put _ _ _) 0 rfl
            have f48 := frame_trans f44 (frameAdvance s.footprint a44 .x17 129 (address l.actualEntry 68) (by simp [ScratchRegister]))
            by_cases one : (x 1).toNat = 129
            ·
              let a52 := setPCs a48 (address l.actualEntry 116)
              have e52 : Executes [event l.actualEntry 68] a48 a52 := by
                let staged := put a48 .nextPC (address l.actualEntry 72)
                have ra : (rX_bits (r 17)).run staged = .ok (129#64) staged := by
                  have read : a48.regs.get? .x17 = some (129#64) := by simp [a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x17 _ (inStage a48 _ _ _ (by decide) read)]
                have rb : (rX_bits (r 15)).run staged = .ok ((x 1).setWidth 64) staged := by
                  have read : a48.regs.get? .x15 = some ((x 1).setWidth 64) := by simp [a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x15 _ (inStage a48 _ _ _ (by decide) read)]
                have chosen : condition .BEQ ((x 1).setWidth 64) (129#64) = true := by
                  simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                  simp [small, zero, high, short, one] <;> omega
                have run := stepBranch h f48 (i := 68) (target := 116) (a := 17) (b := 15)
                  (delta := 48) (by decide) (read_put _ _ _) rfl (by decide)
                  (next _ 68 48) (129#64) ((x 1).setWidth 64) ra rb true chosen
                exact run
              have f52 := frame_trans f48 (frameSetPCs s.footprint a48 (address l.actualEntry 116))
              let a100 := advance a52 .x17 3 (address l.actualEntry 120)
              have e100 : Executes [event l.actualEntry 116] a52 a100 :=
                stepAdd h .minLongOne rfl f52 (read_put _ _ _) 0 rfl
              have f100 := frame_trans f52 (frameAdvance s.footprint a52 .x17 3 (address l.actualEntry 120) (by simp [ScratchRegister]))
              by_cases littleOne : n.toNat < 3
              ·
                let a104 := setPCs a100 (address l.actualEntry 168)
                have e104 : Executes [event l.actualEntry 120] a100 a104 := by
                  let staged := put a100 .nextPC (address l.actualEntry 124)
                  have ra : (rX_bits (r 17)).run staged = .ok (3#64) staged := by
                    have read : a100.regs.get? .x17 = some (3#64) := by simp [a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x17 _ (inStage a100 _ _ _ (by decide) read)]
                  have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                    have read : a100.regs.get? .x13 = some (n) := by simp [a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x13 _ (inStage a100 _ _ _ (by decide) read)]
                  have chosen : condition .BLTU (n) (3#64) = true := by
                    simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                    simp [small, zero, high, short, one, littleOne] <;> omega
                  have run := stepBranch h f100 (i := 120) (target := 168) (a := 17) (b := 13)
                    (delta := 48) (by decide) (read_put _ _ _) rfl (by decide)
                    (next _ 120 48) (3#64) (n) ra rb true chosen
                  exact run
                have f104 := frame_trans f100 (frameSetPCs s.footprint a100 (address l.actualEntry 168))
                have routeEq : route bytes p.expectedTag = .missingOne := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, littleOne, size, signedByte, byteZero, get0, get1]
                have res : DerNext.bounded bytes = none := by
                  simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, size, signedByte, byteZero, get0, get1] <;> omega
                have result := routeOutput _ res
                obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f104 (read_put _ _ _)
                refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                · rw [routeEq]
                  exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e100.append (e104.append (tail))))))))))))))))
                · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                · have initial : a104.mem = s.machine.mem := rfl
                  rw [mem]
                  simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial
              ·
                let a104 := setPCs a100 (address l.actualEntry 124)
                have e104 : Executes [event l.actualEntry 120] a100 a104 := by
                  let staged := put a100 .nextPC (address l.actualEntry 124)
                  have ra : (rX_bits (r 17)).run staged = .ok (3#64) staged := by
                    have read : a100.regs.get? .x17 = some (3#64) := by simp [a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x17 _ (inStage a100 _ _ _ (by decide) read)]
                  have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                    have read : a100.regs.get? .x13 = some (n) := by simp [a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x13 _ (inStage a100 _ _ _ (by decide) read)]
                  have chosen : condition .BLTU (n) (3#64) = false := by
                    simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                    simp [small, zero, high, short, one, littleOne] <;> omega
                  have run := stepBranch h f100 (i := 120) (target := 168) (a := 17) (b := 13)
                    (delta := 48) (by decide) (read_put _ _ _) rfl (by decide)
                    (next _ 120 48) (3#64) (n) ra rb false chosen
                  exact run
                have f104 := frame_trans f100 (frameSetPCs s.footprint a100 (address l.actualEntry 124))
                have get2 := get 2 (by omega)
                let a108 := advance a104 .x15 ((x 2).setWidth 64) (address l.actualEntry 128)
                have e108 : Executes [readAt l.actualEntry 124 (address s.span 2) 1] a104 a108 := by
                  have readSpan : 2 < s.count := by change 2 < n.toNat; omega
                  apply stepByte2At108 h readSpan f104 (read_put _ _ _)
                  simpa [a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
                have f108 := frame_trans f104 (frameAdvance s.footprint a104 .x15 ((x 2).setWidth 64) (address l.actualEntry 128) (by simp [ScratchRegister]))
                let a112 := advance a108 .x17 128 (address l.actualEntry 132)
                have e112 : Executes [event l.actualEntry 128] a108 a112 :=
                  stepAdd h .minLength rfl f108 (read_put _ _ _) 0 rfl
                have f112 := frame_trans f108 (frameAdvance s.footprint a108 .x17 128 (address l.actualEntry 132) (by simp [ScratchRegister]))
                by_cases notMinimal : (x 2).toNat < 128
                ·
                  let a116 := setPCs a112 (address l.actualEntry 168)
                  have e116 : Executes [event l.actualEntry 132] a112 a116 := by
                    let staged := put a112 .nextPC (address l.actualEntry 136)
                    have ra : (rX_bits (r 17)).run staged = .ok (128#64) staged := by
                      have read : a112.regs.get? .x17 = some (128#64) := by simp [a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x17 _ (inStage a112 _ _ _ (by decide) read)]
                    have rb : (rX_bits (r 15)).run staged = .ok ((x 2).setWidth 64) staged := by
                      have read : a112.regs.get? .x15 = some ((x 2).setWidth 64) := by simp [a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x15 _ (inStage a112 _ _ _ (by decide) read)]
                    have chosen : condition .BLTU ((x 2).setWidth 64) (128#64) = true := by
                      simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                      simp [small, zero, high, short, one, littleOne, notMinimal] <;> omega
                    have run := stepBranch h f112 (i := 132) (target := 168) (a := 17) (b := 15)
                      (delta := 36) (by decide) (read_put _ _ _) rfl (by decide)
                      (next _ 132 36) (128#64) ((x 2).setWidth 64) ra rb true chosen
                    exact run
                  have f116 := frame_trans f112 (frameSetPCs s.footprint a112 (address l.actualEntry 168))
                  have routeEq : route bytes p.expectedTag = .nonminimalOne := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, size, signedByte, byteZero, get0, get1, get2]
                  have res : DerNext.bounded bytes = none := by
                    simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, size, signedByte, byteZero, get0, get1, get2] <;> omega
                  have result := routeOutput _ res
                  obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f116 (read_put _ _ _)
                  refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                  · rw [routeEq]
                    exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e100.append (e104.append (e108.append (e112.append (e116.append (tail)))))))))))))))))))
                  · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                  · have initial : a116.mem = s.machine.mem := rfl
                    rw [mem]
                    simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial
                ·
                  let a116 := setPCs a112 (address l.actualEntry 136)
                  have e116 : Executes [event l.actualEntry 132] a112 a116 := by
                    let staged := put a112 .nextPC (address l.actualEntry 136)
                    have ra : (rX_bits (r 17)).run staged = .ok (128#64) staged := by
                      have read : a112.regs.get? .x17 = some (128#64) := by simp [a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x17 _ (inStage a112 _ _ _ (by decide) read)]
                    have rb : (rX_bits (r 15)).run staged = .ok ((x 2).setWidth 64) staged := by
                      have read : a112.regs.get? .x15 = some ((x 2).setWidth 64) := by simp [a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x15 _ (inStage a112 _ _ _ (by decide) read)]
                    have chosen : condition .BLTU ((x 2).setWidth 64) (128#64) = false := by
                      simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                      simp [small, zero, high, short, one, littleOne, notMinimal] <;> omega
                    have run := stepBranch h f112 (i := 132) (target := 168) (a := 17) (b := 15)
                      (delta := 36) (by decide) (read_put _ _ _) rfl (by decide)
                      (next _ 132 36) (128#64) ((x 2).setWidth 64) ra rb false chosen
                    exact run
                  have f116 := frame_trans f112 (frameSetPCs s.footprint a112 (address l.actualEntry 136))
                  let a120 := advance a116 .x16 3 (address l.actualEntry 140)
                  have e120 : Executes [event l.actualEntry 136] a116 a120 :=
                    stepAdd h .longOneStart rfl f116 (read_put _ _ _) 0 rfl
                  have f120 := frame_trans f116 (frameAdvance s.footprint a116 .x16 3 (address l.actualEntry 140) (by simp [ScratchRegister]))
                  let a124 := advance a120 .x17 ((3#64) + ((x 2).setWidth 64)) (address l.actualEntry 144)
                  have e124 : Executes [event l.actualEntry 140] a120 a124 := by
                    apply stepTotal h f120 (read_put _ _ _) (3#64) ((x 2).setWidth 64)
                    all_goals simp [a120, a116, a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  have f124 := frame_trans f120 (frameAdvance s.footprint a120 .x17 ((3#64) + ((x 2).setWidth 64)) (address l.actualEntry 144) (by simp [ScratchRegister]))
                  by_cases onefit : n.toNat < 3 + (x 2).toNat
                  ·
                    let a128 := setPCs a124 (address l.actualEntry 168)
                    have e128 : Executes [event l.actualEntry 144] a124 a128 := by
                      let staged := put a124 .nextPC (address l.actualEntry 148)
                      have ra : (rX_bits (r 17)).run staged = .ok ((3#64) + ((x 2).setWidth 64)) staged := by
                        have read : a124.regs.get? .x17 = some ((3#64) + ((x 2).setWidth 64)) := by simp [a124, a120, a116, a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                          run_read staged .x17 _ (inStage a124 _ _ _ (by decide) read)]
                      have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                        have read : a124.regs.get? .x13 = some (n) := by simp [a124, a120, a116, a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                          run_read staged .x13 _ (inStage a124 _ _ _ (by decide) read)]
                      have chosen : condition .BLTU (n) ((3#64) + ((x 2).setWidth 64)) = true := by
                        simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                        simp [small, zero, high, short, one, littleOne, notMinimal, onefit] <;> omega
                      have run := stepBranch h f124 (i := 144) (target := 168) (a := 17) (b := 13)
                        (delta := 24) (by decide) (read_put _ _ _) rfl (by decide)
                        (next _ 144 24) ((3#64) + ((x 2).setWidth 64)) (n) ra rb true chosen
                      exact run
                    have f128 := frame_trans f124 (frameSetPCs s.footprint a124 (address l.actualEntry 168))
                    have routeEq : route bytes p.expectedTag = .longOne false := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, Nat.not_le.mpr onefit]
                    have res : DerNext.bounded bytes = none := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, Nat.not_le.mpr onefit] <;> omega
                    have result := routeOutput _ res
                    obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f128 (read_put _ _ _)
                    refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                    · rw [routeEq]
                      exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e100.append (e104.append (e108.append (e112.append (e116.append (e120.append (e124.append (e128.append (tail))))))))))))))))))))))
                    · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                    · have initial : a128.mem = s.machine.mem := rfl
                      rw [mem]
                      simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial
                  ·
                    let a128 := setPCs a124 (address l.actualEntry 148)
                    have e128 : Executes [event l.actualEntry 144] a124 a128 := by
                      let staged := put a124 .nextPC (address l.actualEntry 148)
                      have ra : (rX_bits (r 17)).run staged = .ok ((3#64) + ((x 2).setWidth 64)) staged := by
                        have read : a124.regs.get? .x17 = some ((3#64) + ((x 2).setWidth 64)) := by simp [a124, a120, a116, a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                          run_read staged .x17 _ (inStage a124 _ _ _ (by decide) read)]
                      have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                        have read : a124.regs.get? .x13 = some (n) := by simp [a124, a120, a116, a112, a108, a104, a100, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                          run_read staged .x13 _ (inStage a124 _ _ _ (by decide) read)]
                      have chosen : condition .BLTU (n) ((3#64) + ((x 2).setWidth 64)) = false := by
                        simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                        simp [small, zero, high, short, one, littleOne, notMinimal, onefit] <;> omega
                      have run := stepBranch h f124 (i := 144) (target := 168) (a := 17) (b := 13)
                        (delta := 24) (by decide) (read_put _ _ _) rfl (by decide)
                        (next _ 144 24) ((3#64) + ((x 2).setWidth 64)) (n) ra rb false chosen
                      exact run
                    have f128 := frame_trans f124 (frameSetPCs s.footprint a124 (address l.actualEntry 148))
                    have enough : 3 ≤ n.toNat := by omega
                    have minimal : 128 ≤ (x 2).toNat := by omega
                    have routeEq : route bytes p.expectedTag = .longOne true := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, enough, minimal, Nat.not_lt.mp onefit]
                    have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 3, 3 + (x 2).toNat⟩ := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, littleOne, notMinimal, onefit, size, signedByte, byteZero, get0, get1, get2, enough, minimal, Nat.not_lt.mp onefit] <;> omega
                    have result := routeOutput _ res
                    have ptr : a128.regs.get? .x12 = some s.output := by
                      simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a100, a104, a108, a112, a116, a120, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    have tag : a128.regs.get? .x14 = some ((x 0).setWidth 64) := by
                      simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a100, a104, a108, a112, a116, a120, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    have start : a128.regs.get? .x16 = some (3#64) := by
                      simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a100, a104, a108, a112, a116, a120, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    have stop : a128.regs.get? .x17 = some ((3#64) + ((x 2).setWidth 64)) := by
                      simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a100, a104, a108, a112, a116, a120, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    obtain ⟨last, tail, ret, status, frame, mem⟩ := acceptPath h f128 (read_put _ _ _)
                      _ _ _ ptr tag start stop
                    refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                    · rw [routeEq]
                      exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e100.append (e104.append (e108.append (e112.append (e116.append (e120.append (e124.append (e128.append (tail))))))))))))))))))))))
                    · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                    · have initial : a128.mem = s.machine.mem := rfl
                      rw [mem]
                      simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag, signedByte, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte]
                      try simp only [bigEndian]
                      apply patchMemory
                      apply patchMemory
                      exact patchMemory _ _ _ _ initial
            ·
              let a52 := setPCs a48 (address l.actualEntry 72)
              have e52 : Executes [event l.actualEntry 68] a48 a52 := by
                let staged := put a48 .nextPC (address l.actualEntry 72)
                have ra : (rX_bits (r 17)).run staged = .ok (129#64) staged := by
                  have read : a48.regs.get? .x17 = some (129#64) := by simp [a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x17 _ (inStage a48 _ _ _ (by decide) read)]
                have rb : (rX_bits (r 15)).run staged = .ok ((x 1).setWidth 64) staged := by
                  have read : a48.regs.get? .x15 = some ((x 1).setWidth 64) := by simp [a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                    run_read staged .x15 _ (inStage a48 _ _ _ (by decide) read)]
                have chosen : condition .BEQ ((x 1).setWidth 64) (129#64) = false := by
                  simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                  simp [small, zero, high, short, one] <;> omega
                have run := stepBranch h f48 (i := 68) (target := 116) (a := 17) (b := 15)
                  (delta := 48) (by decide) (read_put _ _ _) rfl (by decide)
                  (next _ 68 48) (129#64) ((x 1).setWidth 64) ra rb false chosen
                exact run
              have f52 := frame_trans f48 (frameSetPCs s.footprint a48 (address l.actualEntry 72))
              let a56 := advance a52 .x17 130 (address l.actualEntry 76)
              have e56 : Executes [event l.actualEntry 72] a52 a56 :=
                stepAdd h .longTwo rfl f52 (read_put _ _ _) 0 rfl
              have f56 := frame_trans f52 (frameAdvance s.footprint a52 .x17 130 (address l.actualEntry 76) (by simp [ScratchRegister]))
              by_cases two : (x 1).toNat = 130
              ·
                let a60 := setPCs a56 (address l.actualEntry 80)
                have e60 : Executes [event l.actualEntry 76] a56 a60 := by
                  let staged := put a56 .nextPC (address l.actualEntry 80)
                  have ra : (rX_bits (r 17)).run staged = .ok (130#64) staged := by
                    have read : a56.regs.get? .x17 = some (130#64) := by simp [a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x17 _ (inStage a56 _ _ _ (by decide) read)]
                  have rb : (rX_bits (r 15)).run staged = .ok ((x 1).setWidth 64) staged := by
                    have read : a56.regs.get? .x15 = some ((x 1).setWidth 64) := by simp [a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x15 _ (inStage a56 _ _ _ (by decide) read)]
                  have chosen : condition .BNE ((x 1).setWidth 64) (130#64) = false := by
                    simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                    simp [small, zero, high, short, one, two] <;> omega
                  have run := stepBranch h f56 (i := 76) (target := 168) (a := 17) (b := 15)
                    (delta := 92) (by decide) (read_put _ _ _) rfl (by decide)
                    (next _ 76 92) (130#64) ((x 1).setWidth 64) ra rb false chosen
                  exact run
                have f60 := frame_trans f56 (frameSetPCs s.footprint a56 (address l.actualEntry 80))
                let a64 := advance a60 .x17 4 (address l.actualEntry 84)
                have e64 : Executes [event l.actualEntry 80] a60 a64 :=
                  stepAdd h .minLongTwo rfl f60 (read_put _ _ _) 0 rfl
                have f64 := frame_trans f60 (frameAdvance s.footprint a60 .x17 4 (address l.actualEntry 84) (by simp [ScratchRegister]))
                by_cases littleTwo : n.toNat < 4
                ·
                  let a68 := setPCs a64 (address l.actualEntry 168)
                  have e68 : Executes [event l.actualEntry 84] a64 a68 := by
                    let staged := put a64 .nextPC (address l.actualEntry 88)
                    have ra : (rX_bits (r 17)).run staged = .ok (4#64) staged := by
                      have read : a64.regs.get? .x17 = some (4#64) := by simp [a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x17 _ (inStage a64 _ _ _ (by decide) read)]
                    have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                      have read : a64.regs.get? .x13 = some (n) := by simp [a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x13 _ (inStage a64 _ _ _ (by decide) read)]
                    have chosen : condition .BLTU (n) (4#64) = true := by
                      simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                      simp [small, zero, high, short, one, two, littleTwo] <;> omega
                    have run := stepBranch h f64 (i := 84) (target := 168) (a := 17) (b := 13)
                      (delta := 84) (by decide) (read_put _ _ _) rfl (by decide)
                      (next _ 84 84) (4#64) (n) ra rb true chosen
                    exact run
                  have f68 := frame_trans f64 (frameSetPCs s.footprint a64 (address l.actualEntry 168))
                  have routeEq : route bytes p.expectedTag = .missingTwo := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, size, signedByte, byteZero, get0, get1]
                  have res : DerNext.bounded bytes = none := by
                    simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, size, signedByte, byteZero, get0, get1] <;> omega
                  have result := routeOutput _ res
                  obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f68 (read_put _ _ _)
                  refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                  · rw [routeEq]
                    exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (tail))))))))))))))))))
                  · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                  · have initial : a68.mem = s.machine.mem := rfl
                    rw [mem]
                    simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial
                ·
                  let a68 := setPCs a64 (address l.actualEntry 88)
                  have e68 : Executes [event l.actualEntry 84] a64 a68 := by
                    let staged := put a64 .nextPC (address l.actualEntry 88)
                    have ra : (rX_bits (r 17)).run staged = .ok (4#64) staged := by
                      have read : a64.regs.get? .x17 = some (4#64) := by simp [a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x17 _ (inStage a64 _ _ _ (by decide) read)]
                    have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                      have read : a64.regs.get? .x13 = some (n) := by simp [a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                        run_read staged .x13 _ (inStage a64 _ _ _ (by decide) read)]
                    have chosen : condition .BLTU (n) (4#64) = false := by
                      simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                      simp [small, zero, high, short, one, two, littleTwo] <;> omega
                    have run := stepBranch h f64 (i := 84) (target := 168) (a := 17) (b := 13)
                      (delta := 84) (by decide) (read_put _ _ _) rfl (by decide)
                      (next _ 84 84) (4#64) (n) ra rb false chosen
                    exact run
                  have f68 := frame_trans f64 (frameSetPCs s.footprint a64 (address l.actualEntry 88))
                  have get2 := get 2 (by omega)
                  have get3 := get 3 (by omega)
                  let a72 := advance a68 .x15 ((x 2).setWidth 64) (address l.actualEntry 92)
                  have e72 : Executes [readAt l.actualEntry 88 (address s.span 2) 1] a68 a72 := by
                    have readSpan : 2 < s.count := by change 2 < n.toNat; omega
                    apply stepByte2At72 h readSpan f68 (read_put _ _ _)
                    simpa [a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
                  have f72 := frame_trans f68 (frameAdvance s.footprint a68 .x15 ((x 2).setWidth 64) (address l.actualEntry 92) (by simp [ScratchRegister]))
                  by_cases leading : (x 2).toNat = 0
                  ·
                    let a76 := setPCs a72 (address l.actualEntry 168)
                    have e76 : Executes [event l.actualEntry 92] a72 a76 := by
                      let staged := put a72 .nextPC (address l.actualEntry 96)
                      have ra : (rX_bits (r 0)).run staged = .ok (0#64) staged := rfl
                      have rb : (rX_bits (r 15)).run staged = .ok ((x 2).setWidth 64) staged := by
                        have read : a72.regs.get? .x15 = some ((x 2).setWidth 64) := by simp [a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                          run_read staged .x15 _ (inStage a72 _ _ _ (by decide) read)]
                      have chosen : condition .BEQ ((x 2).setWidth 64) (0#64) = true := by
                        simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                        simp [small, zero, high, short, one, two, littleTwo, leading] <;> omega
                      have run := stepBranch h f72 (i := 92) (target := 168) (a := 0) (b := 15)
                        (delta := 76) (by decide) (read_put _ _ _) rfl (by decide)
                        (next _ 92 76) (0#64) ((x 2).setWidth 64) ra rb true chosen
                      exact run
                    have f76 := frame_trans f72 (frameSetPCs s.footprint a72 (address l.actualEntry 168))
                    have routeEq : route bytes p.expectedTag = .leadingZero := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, size, signedByte, byteZero, get0, get1, get2, get3]
                    have res : DerNext.bounded bytes = none := by
                      simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, size, signedByte, byteZero, get0, get1, get2, get3] <;> omega
                    have result := routeOutput _ res
                    obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f76 (read_put _ _ _)
                    refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                    · rw [routeEq]
                      exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (e72.append (e76.append (tail))))))))))))))))))))
                    · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                    · have initial : a76.mem = s.machine.mem := rfl
                      rw [mem]
                      simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial
                  ·
                    let a76 := setPCs a72 (address l.actualEntry 96)
                    have e76 : Executes [event l.actualEntry 92] a72 a76 := by
                      let staged := put a72 .nextPC (address l.actualEntry 96)
                      have ra : (rX_bits (r 0)).run staged = .ok (0#64) staged := rfl
                      have rb : (rX_bits (r 15)).run staged = .ok ((x 2).setWidth 64) staged := by
                        have read : a72.regs.get? .x15 = some ((x 2).setWidth 64) := by simp [a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                          run_read staged .x15 _ (inStage a72 _ _ _ (by decide) read)]
                      have chosen : condition .BEQ ((x 2).setWidth 64) (0#64) = false := by
                        simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                        simp [small, zero, high, short, one, two, littleTwo, leading] <;> omega
                      have run := stepBranch h f72 (i := 92) (target := 168) (a := 0) (b := 15)
                        (delta := 76) (by decide) (read_put _ _ _) rfl (by decide)
                        (next _ 92 76) (0#64) ((x 2).setWidth 64) ra rb false chosen
                      exact run
                    have f76 := frame_trans f72 (frameSetPCs s.footprint a72 (address l.actualEntry 96))
                    let a80 := advance a76 .x17 ((x 3).setWidth 64) (address l.actualEntry 100)
                    have e80 : Executes [readAt l.actualEntry 96 (address s.span 3) 1] a76 a80 := by
                      have readSpan : 3 < s.count := by change 3 < n.toNat; omega
                      apply stepByte3At80 h readSpan f76 (read_put _ _ _)
                      simpa [a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
                    have f80 := frame_trans f76 (frameAdvance s.footprint a76 .x17 ((x 3).setWidth 64) (address l.actualEntry 100) (by simp [ScratchRegister]))
                    let a84 := advance a80 .x15 ((x 2).setWidth 64 <<< 8) (address l.actualEntry 104)
                    have e84 : Executes [event l.actualEntry 100] a80 a84 := by
                      apply stepLengthShift h f80 (read_put _ _ _) ((x 2).setWidth 64)
                      all_goals simp [a80, a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    have f84 := frame_trans f80 (frameAdvance s.footprint a80 .x15 ((x 2).setWidth 64 <<< 8) (address l.actualEntry 104) (by simp [ScratchRegister]))
                    let a88 := advance a84 .x15 ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64) (address l.actualEntry 108)
                    have e88 : Executes [event l.actualEntry 104] a84 a88 := by
                      apply stepLengthOr h f84 (read_put _ _ _) ((x 2).setWidth 64 <<< 8) ((x 3).setWidth 64)
                      all_goals simp [a84, a80, a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    have f88 := frame_trans f84 (frameAdvance s.footprint a84 .x15 ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64) (address l.actualEntry 108) (by simp [ScratchRegister]))
                    let a92 := advance a88 .x16 4 (address l.actualEntry 112)
                    have e92 : Executes [event l.actualEntry 108] a88 a92 :=
                      stepAdd h .longTwoStart rfl f88 (read_put _ _ _) 0 rfl
                    have f92 := frame_trans f88 (frameAdvance s.footprint a88 .x16 4 (address l.actualEntry 112) (by simp [ScratchRegister]))
                    let a96 := setPCs a92 (address l.actualEntry 140)
                    have e96 : Executes [event l.actualEntry 112] a92 a96 := stepJump h f92 (read_put _ _ _)
                    have f96 := frame_trans f92 (frameSetPCs s.footprint a92 (address l.actualEntry 140))
                    let a124 := advance a96 .x17 ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) (address l.actualEntry 144)
                    have e124 : Executes [event l.actualEntry 140] a96 a124 := by
                      apply stepTotal h f96 (read_put _ _ _) (4#64) ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)
                      all_goals simp [a96, a92, a88, a84, a80, a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    have f124 := frame_trans f96 (frameAdvance s.footprint a96 .x17 ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) (address l.actualEntry 144) (by simp [ScratchRegister]))
                    by_cases twofit : n.toNat < 4 + (256 * (x 2).toNat + (x 3).toNat)
                    ·
                      let a128 := setPCs a124 (address l.actualEntry 168)
                      have e128 : Executes [event l.actualEntry 144] a124 a128 := by
                        let staged := put a124 .nextPC (address l.actualEntry 148)
                        have ra : (rX_bits (r 17)).run staged = .ok ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) staged := by
                          have read : a124.regs.get? .x17 = some ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) := by simp [a124, a96, a92, a88, a84, a80, a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                            run_read staged .x17 _ (inStage a124 _ _ _ (by decide) read)]
                        have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                          have read : a124.regs.get? .x13 = some (n) := by simp [a124, a96, a92, a88, a84, a80, a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                            run_read staged .x13 _ (inStage a124 _ _ _ (by decide) read)]
                        have chosen : condition .BLTU (n) ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) = true := by
                          simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                          simp [small, zero, high, short, one, two, littleTwo, leading, twofit] <;> omega
                        have run := stepBranch h f124 (i := 144) (target := 168) (a := 17) (b := 13)
                          (delta := 24) (by decide) (read_put _ _ _) rfl (by decide)
                          (next _ 144 24) ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) (n) ra rb true chosen
                        exact run
                      have f128 := frame_trans f124 (frameSetPCs s.footprint a124 (address l.actualEntry 168))
                      have routeEq : route bytes p.expectedTag = .longTwo false := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, Nat.not_le.mpr twofit]
                      have res : DerNext.bounded bytes = none := by
                        simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, Nat.not_le.mpr twofit] <;> omega
                      have result := routeOutput _ res
                      obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f128 (read_put _ _ _)
                      refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                      · rw [routeEq]
                        exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92.append (e96.append (e124.append (e128.append (tail)))))))))))))))))))))))))))
                      · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                      · have initial : a128.mem = s.machine.mem := rfl
                        rw [mem]
                        simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial
                    ·
                      let a128 := setPCs a124 (address l.actualEntry 148)
                      have e128 : Executes [event l.actualEntry 144] a124 a128 := by
                        let staged := put a124 .nextPC (address l.actualEntry 148)
                        have ra : (rX_bits (r 17)).run staged = .ok ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) staged := by
                          have read : a124.regs.get? .x17 = some ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) := by simp [a124, a96, a92, a88, a84, a80, a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                            run_read staged .x17 _ (inStage a124 _ _ _ (by decide) read)]
                        have rb : (rX_bits (r 13)).run staged = .ok (n) staged := by
                          have read : a124.regs.get? .x13 = some (n) := by simp [a124, a96, a92, a88, a84, a80, a76, a72, a68, a64, a60, a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                            run_read staged .x13 _ (inStage a124 _ _ _ (by decide) read)]
                        have chosen : condition .BLTU (n) ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) = false := by
                          simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                          simp [small, zero, high, short, one, two, littleTwo, leading, twofit] <;> omega
                        have run := stepBranch h f124 (i := 144) (target := 168) (a := 17) (b := 13)
                          (delta := 24) (by decide) (read_put _ _ _) rfl (by decide)
                          (next _ 144 24) ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) (n) ra rb false chosen
                        exact run
                      have f128 := frame_trans f124 (frameSetPCs s.footprint a124 (address l.actualEntry 148))
                      have enough : 4 ≤ n.toNat := by omega
                      have minimal : 0 < (x 2).toNat := by omega
                      have routeEq : route bytes p.expectedTag = .longTwo true := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, enough, minimal, Nat.not_lt.mp twofit]
                      have res : DerNext.bounded bytes = some ⟨UInt8.ofBitVec (x 0), 4, 4 + (256 * (x 2).toNat + (x 3).toNat)⟩ := by
                        simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, littleTwo, leading, twofit, size, signedByte, byteZero, get0, get1, get2, get3, enough, minimal, Nat.not_lt.mp twofit] <;> omega
                      have result := routeOutput _ res
                      have ptr : a128.regs.get? .x12 = some s.output := by
                        simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a56, a60, a64, a68, a72, a76, a80, a84, a88, a92, a96, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      have tag : a128.regs.get? .x14 = some ((x 0).setWidth 64) := by
                        simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a56, a60, a64, a68, a72, a76, a80, a84, a88, a92, a96, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      have start : a128.regs.get? .x16 = some (4#64) := by
                        simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a56, a60, a64, a68, a72, a76, a80, a84, a88, a92, a96, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      have stop : a128.regs.get? .x17 = some ((4#64) + ((x 2).setWidth 64 <<< 8 ||| (x 3).setWidth 64)) := by
                        simp [a0, counted, saved, a4, a8, a12, a16, a20, a24, afterTag, loadedTag, a28, a32, a36, a40, a44, a48, a52, a56, a60, a64, a68, a72, a76, a80, a84, a88, a92, a96, a124, a128, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                      obtain ⟨last, tail, ret, status, frame, mem⟩ := acceptPath h f128 (read_put _ _ _)
                        _ _ _ ptr tag start stop
                      refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                      · rw [routeEq]
                        exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92.append (e96.append (e124.append (e128.append (tail)))))))))))))))))))))))))))
                      · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                      · have initial : a128.mem = s.machine.mem := rfl
                        rw [mem]
                        simp only [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag, signedByte, BitVec.ofNat_add, BitVec.ofNat_mul, wordOfByte]
                        try simp only [bigEndian]
                        apply patchMemory
                        apply patchMemory
                        exact patchMemory _ _ _ _ initial
              ·
                let a60 := setPCs a56 (address l.actualEntry 168)
                have e60 : Executes [event l.actualEntry 76] a56 a60 := by
                  let staged := put a56 .nextPC (address l.actualEntry 80)
                  have ra : (rX_bits (r 17)).run staged = .ok (130#64) staged := by
                    have read : a56.regs.get? .x17 = some (130#64) := by simp [a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x17 _ (inStage a56 _ _ _ (by decide) read)]
                  have rb : (rX_bits (r 15)).run staged = .ok ((x 1).setWidth 64) staged := by
                    have read : a56.regs.get? .x15 = some ((x 1).setWidth 64) := by simp [a56, a52, a48, a44, a40, a36, a32, afterTag, loadedTag, a28, a24, a20, a16, a12, a8, a4, a0, counted, saved, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
                    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                      run_read staged .x15 _ (inStage a56 _ _ _ (by decide) read)]
                  have chosen : condition .BNE ((x 1).setWidth 64) (130#64) = true := by
                    simp only [branchBelow, branchEqual, branchNe, tagNat, bigEndian, BitVec.toNat_add, BitVec.toNat_mul, byteNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, sum2, sum3, sum4, sumLong]
                    simp [small, zero, high, short, one, two] <;> omega
                  have run := stepBranch h f56 (i := 76) (target := 168) (a := 17) (b := 15)
                    (delta := 92) (by decide) (read_put _ _ _) rfl (by decide)
                    (next _ 76 92) (130#64) ((x 1).setWidth 64) ra rb true chosen
                  exact run
                have f60 := frame_trans f56 (frameSetPCs s.footprint a56 (address l.actualEntry 168))
                have routeEq : route bytes p.expectedTag = .badLength := by simp [route, wantedNat, ← matchesTag, small, zero, high, short, one, two, size, signedByte, byteZero, get0, get1]
                have res : DerNext.bounded bytes = none := by
                  simp [DerNext.bounded, lengthField, small, zero, high, short, one, two, size, signedByte, byteZero, get0, get1]
                have result := routeOutput _ res
                obtain ⟨last, tail, ret, status, frame, mem⟩ := rejectPath h f60 (read_put _ _ _)
                refine ⟨last, ?_, ret, ?_, frame, ?_⟩
                · rw [routeEq]
                  exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (tagPrefix.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (tail))))))))))))))))
                · simpa [result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using status
                · have initial : a60.mem = s.machine.mem := rfl
                  rw [mem]
                  simpa [specMemory, result, outcomeOf, Option.bind, signedByte, if_pos matchesTag] using initial

private theorem modelExec {l s} (h : Loaded l s) :
    ∃ t, registered.run l s (trace (key l s)) t ∧
      t.physicalAt = s.physicalAt ∧
      t.machine.regs.get? .x10 = some (results (key l s)).1 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧
      t.machine.mem = specMemory (key l s) s := by
  obtain ⟨machine, run, pc, status, frame, mem⟩ := modelWalk h
  refine ⟨{s with machine := machine}, ⟨⟨machine, rfl, run, pc⟩, ?_⟩, rfl, status, frame, mem⟩
  intro e member equal
  apply h.returnOutside
  rw [← equal]
  exact (traceSafe _ h.geometry e member).1

private theorem addressSplit (p : Address) (i j : Nat) :
    address (address p i) j = address p (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem separateOffsets (p : Address) (i j : Nat) (hi : i < 24) (hj : j < 24)
    (different : i ≠ j) : (address p i).toNat ≠ (address p j).toNat := by
  intro eq
  have same := congrArg (fun a : Address => a - p) (BitVec.eq_of_toNat_eq eq)
  change p + BitVec.ofNat 64 i - p = p + BitVec.ofNat 64 j - p at same
  have eq' : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  apply different
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] using congrArg BitVec.toNat eq'

private theorem readWord (t : Guest) (a v : Address)
    (atByte : ∀ j < 8, before t (address a j) = (v >>> (8*j)).setWidth 8) :
    word t a = v := by
  let mapping := {t.mapping with byteAt := before t}
  change mappedBytes mapping a 8 = _
  have zero : a = address a 0 := by simp [address]
  conv => lhs; arg 2; rw [zero]
  simp only [mappedBytes, mapping, next]
  rw [atByte 0 (by decide), atByte 1 (by decide), atByte 2 (by decide),
    atByte 3 (by decide), atByte 4 (by decide), atByte 5 (by decide),
    atByte 6 (by decide), atByte 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

private theorem outputWords {l s t} (h : Loaded l s)
    (same : t.physicalAt = s.physicalAt) (mem : t.machine.mem = specMemory (key l s) s) :
    (match (results (key l s)).2 with
      | some (tag, start, stop) => word t s.output = tag ∧
          word t (address s.output 8) = start ∧ word t (address s.output 16) = stop
      | none => before t = before s) ∧
    (∀ a, ¬ (region s.output 24).Contains a → before t a = before s a) := by
  cases value : (results (key l s)).2 with
  | none =>
    have all : before t = before s := by
      funext a
      simp [before, same, mem, specMemory, value]
    exact ⟨all, fun a _ => congrFun all a⟩
  | some v =>
    rcases v with ⟨tag, start, stop⟩
    let phys := s.physicalAt s.output
    let a := patchWord s.machine phys tag
    let b := patchWord a (address phys 8) start
    let c := patchWord b (address phys 16) stop
    have memory : t.machine.mem = c.mem := by simpa [specMemory, value, c, b, a, phys] using mem
    have physical (off j : Nat) (bound : off + j < 24) :
        s.physicalAt (address (address s.output off) j) = address phys (off + j) := by
      rw [addressSplit]
      exact h.physicalOutput _ bound
    have outsideWord (q : Address) (off j : Nat) (hb : off + j < 24)
        (block : q = address phys (off + j)) (atOffset : Nat)
        (good : atOffset + 8 ≤ 24) (apart : ∀ i < 8, off + j ≠ atOffset + i) :
        ∀ i < 8, q.toNat ≠ (address phys atOffset + BitVec.ofNat 64 i).toNat := by
      intro i hi
      rw [block, next]
      exact separateOffsets phys _ _ hb (by omega) (apart i hi)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · apply readWord
      intro j hj
      have hp : s.physicalAt (address s.output j) = address phys j := h.physicalOutput _ (by omega)
      unfold before
      rw [same, hp, memory]
      have p16 := outsideWord (address phys j) 0 j (by omega) (by simp) 16 (by decide) (by omega)
      have p8 := outsideWord (address phys j) 0 j (by omega) (by simp) 8 (by decide) (by omega)
      rw [show c = patchWord b (address phys 16) stop from rfl, patchWord_outside _ _ _ _ p16,
        show b = patchWord a (address phys 8) start from rfl, patchWord_outside _ _ _ _ p8]
      exact congrArg (fun o => Option.getD o 0) (patchWord_byte s.machine phys tag j hj)
    · apply readWord
      intro j hj
      unfold before
      rw [same, physical 8 j (by omega), memory]
      have apart := outsideWord (address phys (8 + j)) 8 j (by omega) rfl 16 (by decide) (by omega)
      rw [show c = patchWord b (address phys 16) stop from rfl, patchWord_outside _ _ _ _ apart, ← next]
      exact congrArg (fun o => Option.getD o 0) (patchWord_byte a (address phys 8) start j hj)
    · apply readWord
      intro j hj
      unfold before
      rw [same, physical 16 j (by omega), memory, ← next]
      exact congrArg (fun o => Option.getD o 0) (patchWord_byte b (address phys 16) stop j hj)
    · intro q hq
      unfold before
      rw [same, memory]
      have outside (k : Nat) (hk : k + 8 ≤ 24) :
          ∀ i < 8, (s.physicalAt q).toNat ≠ (address phys k + BitVec.ofNat 64 i).toNat := by
        intro i hi eq
        rw [next] at eq
        exact h.outputNoSynonym q hq _ (by omega) (BitVec.eq_of_toNat_eq eq)
      rw [show c = patchWord b (address phys 16) stop from rfl, patchWord_outside _ _ _ _ (outside 16 (by decide)),
        show b = patchWord a (address phys 8) start from rfl, patchWord_outside _ _ _ _ (outside 8 (by decide))]
      exact congrArg (fun o => Option.getD o 0) (patchWord_outside s.machine phys tag _
        (by simpa [address] using outside 0 (by decide)))

theorem linux_equal : LinuxExpected := by
  have result {l s t events} (h : Loaded l s) (run : registered.run l s events t) :
      t.physicalAt = s.physicalAt ∧
      t.machine.regs.get? .x10 = some (results (key l s)).1 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧ t.machine.mem = specMemory (key l s) s ∧
      events = trace (key l s) := by
    obtain ⟨u, chosen, same, status, frame, mem⟩ := modelExec h
    obtain ⟨⟨a, rfl, aRun, aPC⟩, aEarly⟩ := run
    obtain ⟨⟨b, rfl, bRun, bPC⟩, bEarly⟩ := chosen
    obtain ⟨rfl, rfl⟩ := Executes.unique aRun bRun aPC bPC aEarly bEarly
    exact ⟨same, status, frame, mem, rfl⟩
  apply completed registered
  · intro l s t h run
    change (t.machine.regs.get? .x10).getD 0 = _
    rw [(result h run).2.1]
    rfl
  · intro l s t h run
    obtain ⟨same, _, frame, mem, _⟩ := result h run
    exact ⟨(outputWords h same mem).1, (outputWords h same mem).2, frame⟩
  · intro l s h e member
    exact ⟨(traceSafe _ h.geometry e member).1,
      (traceSafe _ h.geometry e member).2.1, (traceSafe _ h.geometry e member).2.2.1⟩
  · intro l s t h run
    have frame := (result h run).2.2.1
    obtain ⟨⟨machine, rfl, _, pc⟩, _⟩ := run
    exact ⟨pc, frame.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec h
      exact ⟨t, run⟩
    · intro l s h
      change (trace (key l s)).length ≤ 44
      unfold trace
      rw [List.length_map]
      cases route ⟨(key l s).bytes.toArray⟩ (key l s).expectedTag
      all_goals try (rename_i b; cases b)
      all_goals decide +kernel
  · intro l s t events h run
    exact (result h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    exact if_pos (traceSafe _ h.geometry e member).2.2.2

end Quic.DerTake.RISCV64
