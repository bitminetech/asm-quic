import Proofs.QuicCertAlgRISCV64Steps
import Proofs.QuicCertAlgReference
import Proofs.QuicCertAlgBaseline

set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 12000000

noncomputable section
namespace Quic.CertAlg.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem addressNext (p : Address) (i : Nat) :
    address p i + 1#64 = address p (i+1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private structure Ready (l : Load .linuxRV) (s : Guest) (t : RAMMachine)
    (value : Address) : Prop where
  frame : ProtectedFrame s.footprint s.machine t
  pc : t.regs.get? .PC = some (address l.actualEntry 112)
  out : t.regs.get? .x12 = some s.output
  number : t.regs.get? .x13 = some value


private theorem packAppend {n : Nat} (high : BitVec n) (low : BitVec 8) :
    (high ++ low).setWidth 64 = ((high.setWidth 64) <<< 8) ||| low.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlo : i < 8
  · simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, hlo, show ¬ 8 ≤ i by omega]
  · have step : i - 8 < 64 := by omega
    simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, hlo, step, show 8 ≤ i by omega]

private theorem packMapped (m : LinuxMapping) (a : Address) (n : Nat) :
    pack (slice m.byteAt a n) = (mappedBytes m a n).setWidth 64 := by
  have byte (b : BitVec 8) : (UInt8.ofNat b.toNat).toBitVec = b := by
    change BitVec.ofNat 8 b.toNat = b
    simp
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [pack, slice, mappedBytes, byte, BitVec.zeroExtend]
    | succ n =>
      change (pack (slice m.byteAt (a + 1#64) (n+1)) <<< 8) |||
        (UInt8.ofNat (m.byteAt a).toNat).toBitVec.zeroExtend 64 = _
      rw [ih, byte]
      exact (packAppend (mappedBytes m (a + 1#64) (n+1)) (m.byteAt a)).symm

private theorem readX6Next (s : RAMMachine) (next v : Address)
    (src : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run (put s .nextPC next) = .ok v (put s .nextPC next) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x6 _ (inStage s next _ _ (by decide) src)]

private theorem leaves {l s} (h : Loaded l s) :
    let p := key l s
    ∃ t, Executes ((trace p).take ((trace p).length - 3)) s.machine t ∧
      Ready l s t (reference p.bytes).2 ∧ t.mem = s.machine.mem := by
  let p := key l s
  let base := l.actualEntry
  let n := mappedBytes s.mapping s.countPointer 8
  let ph := mappedBytes s.mapping (address s.span 0) 8
  let pt := (mappedBytes s.mapping (address s.span 8) 2).zeroExtend 64
  let eh := (mappedBytes s.mapping (address s.span 0) 4).zeroExtend 64
  let et := (mappedBytes s.mapping (address s.span 4) 1).zeroExtend 64
  have preview : route p.bytes = wordRoute n.toNat ph pt eh et := by
    change route (slice s.mapping.byteAt s.span n.toNat) = _
    simpa [packMapped, ph, pt, eh, et, address, BitVec.zeroExtend] using
      slice_route s.mapping.byteAt s.span n.toNat
  let t0 := s.machine
  have pc0 : t0.regs.get? .PC = some (address base 0) := by simpa [address] using h.atPC
  have f0 : ProtectedFrame s.footprint s.machine t0 := frame_refl _ _
  let t4 := advance t0 .x5 n (address base 4)
  have e0 : Executes [readAt base 0 s.countPointer 8] t0 t4 :=
    load_0 h f0 pc0 h.atCount
  have f4 : ProtectedFrame s.footprint s.machine t4 :=
    frame_trans f0 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have pc4 : t4.regs.get? .PC = some (address base 4) := atAdvance _ _ _ _
  let t8 := advance t4 .x13 0 (address base 8)
  have e4 : Executes [event base 4] t4 t8 :=
    stepAdd h .at4 rfl f4 pc4 0 rfl
  have f8 : ProtectedFrame s.footprint s.machine t8 :=
    frame_trans f4 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have pc8 : t8.regs.get? .PC = some (address base 8) := atAdvance _ _ _ _
  let t12 := advance t8 .x6 10 (address base 12)
  have e8 : Executes [event base 8] t8 t12 :=
    stepAdd h .at8 rfl f8 pc8 0 rfl
  have f12 : ProtectedFrame s.footprint s.machine t12 :=
    frame_trans f8 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have pc12 : t12.regs.get? .PC = some (address base 12) := atAdvance _ _ _ _
  have branch12 := branch_12 h n 10#64 f12 pc12 (by simp [t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
  by_cases short : n = 10#64
  · have decision : (n != 10#64) = false := by simp [short]
    let t16 := setPCs t12 (address base 16)
    have e12 : Executes [event base 12] t12 t16 := by
      simpa only [t16, decision, Bool.false_eq_true, if_false] using branch12
    have f16 : ProtectedFrame s.footprint s.machine t16 := frame_trans f12 (frameSetPCs _ _ _)
    have pc16 : t16.regs.get? .PC = some (address base 16) := atSetPCs _ _
    have n10 : n.toNat = 10 := by rw [short]; decide
    have extent10 : s.count = 10 := n10
    let t20 := advance t16 .x7 ph (address base 20)
    have e16 : Executes [readAt base 16 (address s.span 0) 8] t16 t20 :=
      load_16 h (by rw [extent10]; decide) f16 pc16 (by simpa [t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
    have f20 : ProtectedFrame s.footprint s.machine t20 :=
      frame_trans f16 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc20 : t20.regs.get? .PC = some (address base 20) := atAdvance _ _ _ _
    let t24 := advance t20 .x6 0x87ba000 (address base 24)
    have e20 : Executes [event base 20] t20 t24 :=
      imm_20 h f20 pc20
    have f24 : ProtectedFrame s.footprint s.machine t24 :=
      frame_trans f20 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc24 : t24.regs.get? .PC = some (address base 24) := atAdvance _ _ _ _
    let t28 := advance t24 .x6 0x87b9c91 (address base 28)
    have e24 : Executes [event base 24] t24 t28 :=
      stepAdd h .at24 rfl f24 pc24 0x87ba000 (readX6Next _ _ _ (by simp [t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
    have f28 : ProtectedFrame s.footprint s.machine t28 :=
      frame_trans f24 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc28 : t28.regs.get? .PC = some (address base 28) := atAdvance _ _ _ _
    let t32 := advance t28 .x6 0x21ee7244000 (address base 32)
    have e28 : Executes [event base 28] t28 t32 :=
      imm_28 h f28 pc28 (by simp [t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    have f32 : ProtectedFrame s.footprint s.machine t32 :=
      frame_trans f28 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc32 : t32.regs.get? .PC = some (address base 32) := atAdvance _ _ _ _
    let t36 := advance t32 .x6 0x21ee7244315 (address base 36)
    have e32 : Executes [event base 32] t32 t36 :=
      stepAdd h .at32 rfl f32 pc32 0x21ee7244000 (readX6Next _ _ _ (by simp [t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
    have f36 : ProtectedFrame s.footprint s.machine t36 :=
      frame_trans f32 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc36 : t36.regs.get? .PC = some (address base 36) := atAdvance _ _ _ _
    let t40 := advance t36 .x6 0x21ee72443150000 (address base 40)
    have e36 : Executes [event base 36] t36 t40 :=
      imm_36 h f36 pc36 (by simp [t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    have f40 : ProtectedFrame s.footprint s.machine t40 :=
      frame_trans f36 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc40 : t40.regs.get? .PC = some (address base 40) := atAdvance _ _ _ _
    let t44 := advance t40 .x6 0x21ee72443150403 (address base 44)
    have e40 : Executes [event base 40] t40 t44 :=
      stepAdd h .at40 rfl f40 pc40 0x21ee72443150000 (readX6Next _ _ _ (by simp [t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
    have f44 : ProtectedFrame s.footprint s.machine t44 :=
      frame_trans f40 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc44 : t44.regs.get? .PC = some (address base 44) := atAdvance _ _ _ _
    let t48 := advance t44 .x6 0x043dce48862a0806 (address base 48)
    have e44 : Executes [event base 44] t44 t48 :=
      imm_44 h f44 pc44 (by simp [t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    have f48 : ProtectedFrame s.footprint s.machine t48 :=
      frame_trans f44 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc48 : t48.regs.get? .PC = some (address base 48) := atAdvance _ _ _ _
    have branch48 := branch_48 h ph 0x043dce48862a0806#64 f48 pc48 (by simp [t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    by_cases phcmp : ph = 0x043dce48862a0806#64
    · have decision : (ph != 0x043dce48862a0806#64) = false := by simp [phcmp]
      let t52 := setPCs t48 (address base 52)
      have e48 : Executes [event base 48] t48 t52 := by
        simpa only [t52, decision, Bool.false_eq_true, if_false] using branch48
      have f52 : ProtectedFrame s.footprint s.machine t52 := frame_trans f48 (frameSetPCs _ _ _)
      have pc52 : t52.regs.get? .PC = some (address base 52) := atSetPCs _ _
      let t56 := advance t52 .x7 pt (address base 56)
      have e52 : Executes [readAt base 52 (address s.span 8) 2] t52 t56 :=
        load_52 h (by rw [extent10]; decide) f52 pc52 (by simpa [t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
      have f56 : ProtectedFrame s.footprint s.machine t56 :=
        frame_trans f52 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc56 : t56.regs.get? .PC = some (address base 56) := atAdvance _ _ _ _
      let t60 := advance t56 .x6 0x0203 (address base 60)
      have e56 : Executes [event base 56] t56 t60 :=
        stepAdd h .at56 rfl f56 pc56 0 rfl
      have f60 : ProtectedFrame s.footprint s.machine t60 :=
        frame_trans f56 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc60 : t60.regs.get? .PC = some (address base 60) := atAdvance _ _ _ _
      have branch60 := branch_60 h pt 0x0203#64 f60 pc60 (by simp [t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      by_cases ptcmp : pt = 0x0203#64
      · have decision : (pt != 0x0203#64) = false := by simp [ptcmp]
        let t64 := setPCs t60 (address base 64)
        have e60 : Executes [event base 60] t60 t64 := by
          simpa only [t64, decision, Bool.false_eq_true, if_false] using branch60
        have f64 : ProtectedFrame s.footprint s.machine t64 := frame_trans f60 (frameSetPCs _ _ _)
        have pc64 : t64.regs.get? .PC = some (address base 64) := atSetPCs _ _
        let t68 := advance t64 .x13 1 (address base 68)
        have e64 : Executes [event base 64] t64 t68 :=
          stepAdd h .at64 rfl f64 pc64 0 rfl
        have f68 : ProtectedFrame s.footprint s.machine t68 :=
          frame_trans f64 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc68 : t68.regs.get? .PC = some (address base 68) := atAdvance _ _ _ _
        let t112 := setPCs t68 (address base 112)
        have e68 : Executes [event base 68] t68 t112 := stepJump h f68 pc68
        have f112 : ProtectedFrame s.footprint s.machine t112 := frame_trans f68 (frameSetPCs _ _ _)
        have pc112 : t112.regs.get? .PC = some (address base 112) := atSetPCs _ _
        have path : route p.bytes = .p256 := by simp [preview, wordRoute, n10, phcmp, ptcmp]
        refine ⟨t112, ?_, ⟨f112, pc112, ?_, ?_⟩, rfl⟩
        · rw [trace, path]
          exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68)))))))))))))))))
        · simpa [t112, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
        · rw [reference_correct, routeValue, path]
          simp [t112, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
      · have decision : (pt != 0x0203#64) = true := bne_iff_ne.mpr ptcmp
        let t112 := setPCs t60 (address base 112)
        have e60 : Executes [event base 60] t60 t112 := by
          simpa only [t112, decision, if_true] using branch60
        have f112 : ProtectedFrame s.footprint s.machine t112 := frame_trans f60 (frameSetPCs _ _ _)
        have pc112 : t112.regs.get? .PC = some (address base 112) := atSetPCs _ _
        have path : route p.bytes = .p256Tail := by simp [preview, wordRoute, n10, phcmp, ptcmp]
        refine ⟨t112, ?_, ⟨f112, pc112, ?_, ?_⟩, rfl⟩
        · rw [trace, path]
          exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60)))))))))))))))
        · simpa [t112, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
        · rw [reference_correct, routeValue, path]
          simp [t112, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
    · have decision : (ph != 0x043dce48862a0806#64) = true := bne_iff_ne.mpr phcmp
      let t112 := setPCs t48 (address base 112)
      have e48 : Executes [event base 48] t48 t112 := by
        simpa only [t112, decision, if_true] using branch48
      have f112 : ProtectedFrame s.footprint s.machine t112 := frame_trans f48 (frameSetPCs _ _ _)
      have pc112 : t112.regs.get? .PC = some (address base 112) := atSetPCs _ _
      have path : route p.bytes = .p256Head := by simp [preview, wordRoute, n10, phcmp]
      refine ⟨t112, ?_, ⟨f112, pc112, ?_, ?_⟩, rfl⟩
      · rw [trace, path]
        exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48))))))))))))
      · simpa [t112, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
      · rw [reference_correct, routeValue, path]
        simp [t112, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
  · have decision : (n != 10#64) = true := bne_iff_ne.mpr short
    let t72 := setPCs t12 (address base 72)
    have e12 : Executes [event base 12] t12 t72 := by
      simpa only [t72, decision, if_true] using branch12
    have f72 : ProtectedFrame s.footprint s.machine t72 := frame_trans f12 (frameSetPCs _ _ _)
    have pc72 : t72.regs.get? .PC = some (address base 72) := atSetPCs _ _
    have n10 : n.toNat ≠ 10 := fun e => short (BitVec.eq_of_toNat_eq e)
    let t76 := advance t72 .x6 5 (address base 76)
    have e72 : Executes [event base 72] t72 t76 :=
      stepAdd h .at72 rfl f72 pc72 0 rfl
    have f76 : ProtectedFrame s.footprint s.machine t76 :=
      frame_trans f72 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc76 : t76.regs.get? .PC = some (address base 76) := atAdvance _ _ _ _
    have branch76 := branch_76 h n 5#64 f76 pc76 (by simp [t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    by_cases short5 : n = 5#64
    · have decision : (n != 5#64) = false := by simp [short5]
      let t80 := setPCs t76 (address base 80)
      have e76 : Executes [event base 76] t76 t80 := by
        simpa only [t80, decision, Bool.false_eq_true, if_false] using branch76
      have f80 : ProtectedFrame s.footprint s.machine t80 := frame_trans f76 (frameSetPCs _ _ _)
      have pc80 : t80.regs.get? .PC = some (address base 80) := atSetPCs _ _
      have n5 : n.toNat = 5 := by rw [short5]; decide
      have extent5 : s.count = 5 := n5
      let t84 := advance t80 .x7 eh (address base 84)
      have e80 : Executes [readAt base 80 (address s.span 0) 4] t80 t84 :=
        load_80 h (by rw [extent5]; decide) f80 pc80 (by simpa [t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
      have f84 : ProtectedFrame s.footprint s.machine t84 :=
        frame_trans f80 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc84 : t84.regs.get? .PC = some (address base 84) := atAdvance _ _ _ _
      let t88 := advance t84 .x6 0x652b0000 (address base 88)
      have e84 : Executes [event base 84] t84 t88 :=
        imm_84 h f84 pc84
      have f88 : ProtectedFrame s.footprint s.machine t88 :=
        frame_trans f84 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc88 : t88.regs.get? .PC = some (address base 88) := atAdvance _ _ _ _
      let t92 := advance t88 .x6 0x652b0306 (address base 92)
      have e88 : Executes [event base 88] t88 t92 :=
        stepAdd h .at88 rfl f88 pc88 0x652b0000 (readX6Next _ _ _ (by simp [t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
      have f92 : ProtectedFrame s.footprint s.machine t92 :=
        frame_trans f88 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc92 : t92.regs.get? .PC = some (address base 92) := atAdvance _ _ _ _
      have branch92 := branch_92 h eh 0x652b0306#64 f92 pc92 (by simp [t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      by_cases ehcmp : eh = 0x652b0306#64
      · have decision : (eh != 0x652b0306#64) = false := by simp [ehcmp]
        let t96 := setPCs t92 (address base 96)
        have e92 : Executes [event base 92] t92 t96 := by
          simpa only [t96, decision, Bool.false_eq_true, if_false] using branch92
        have f96 : ProtectedFrame s.footprint s.machine t96 := frame_trans f92 (frameSetPCs _ _ _)
        have pc96 : t96.regs.get? .PC = some (address base 96) := atSetPCs _ _
        let t100 := advance t96 .x7 et (address base 100)
        have e96 : Executes [readAt base 96 (address s.span 4) 1] t96 t100 :=
          load_96 h (by rw [extent5]; decide) f96 pc96 (by simpa [t96, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
        have f100 : ProtectedFrame s.footprint s.machine t100 :=
          frame_trans f96 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc100 : t100.regs.get? .PC = some (address base 100) := atAdvance _ _ _ _
        let t104 := advance t100 .x6 0x70 (address base 104)
        have e100 : Executes [event base 100] t100 t104 :=
          stepAdd h .at100 rfl f100 pc100 0 rfl
        have f104 : ProtectedFrame s.footprint s.machine t104 :=
          frame_trans f100 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc104 : t104.regs.get? .PC = some (address base 104) := atAdvance _ _ _ _
        have branch104 := branch_104 h et 0x70#64 f104 pc104 (by simp [t104, t100, t96, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t104, t100, t96, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
        by_cases etcmp : et = 0x70#64
        · have decision : (et != 0x70#64) = false := by simp [etcmp]
          let t108 := setPCs t104 (address base 108)
          have e104 : Executes [event base 104] t104 t108 := by
            simpa only [t108, decision, Bool.false_eq_true, if_false] using branch104
          have f108 : ProtectedFrame s.footprint s.machine t108 := frame_trans f104 (frameSetPCs _ _ _)
          have pc108 : t108.regs.get? .PC = some (address base 108) := atSetPCs _ _
          let t112 := advance t108 .x13 2 (address base 112)
          have e108 : Executes [event base 108] t108 t112 :=
            stepAdd h .at108 rfl f108 pc108 0 rfl
          have f112 : ProtectedFrame s.footprint s.machine t112 :=
            frame_trans f108 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          have pc112 : t112.regs.get? .PC = some (address base 112) := atAdvance _ _ _ _
          have path : route p.bytes = .ed := by simp [preview, wordRoute, n10, n5, ehcmp, etcmp]
          refine ⟨t112, ?_, ⟨f112, pc112, ?_, ?_⟩, rfl⟩
          · rw [trace, path]
            exact e0.append (e4.append (e8.append (e12.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92.append (e96.append (e100.append (e104.append (e108)))))))))))))
          · simpa [t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
          · rw [reference_correct, routeValue, path]
            simp [t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
        · have decision : (et != 0x70#64) = true := bne_iff_ne.mpr etcmp
          let t112 := setPCs t104 (address base 112)
          have e104 : Executes [event base 104] t104 t112 := by
            simpa only [t112, decision, if_true] using branch104
          have f112 : ProtectedFrame s.footprint s.machine t112 := frame_trans f104 (frameSetPCs _ _ _)
          have pc112 : t112.regs.get? .PC = some (address base 112) := atSetPCs _ _
          have path : route p.bytes = .edTail := by simp [preview, wordRoute, n10, n5, ehcmp, etcmp]
          refine ⟨t112, ?_, ⟨f112, pc112, ?_, ?_⟩, rfl⟩
          · rw [trace, path]
            exact e0.append (e4.append (e8.append (e12.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92.append (e96.append (e100.append (e104))))))))))))
          · simpa [t112, t104, t100, t96, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
          · rw [reference_correct, routeValue, path]
            simp [t112, t104, t100, t96, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
      · have decision : (eh != 0x652b0306#64) = true := bne_iff_ne.mpr ehcmp
        let t112 := setPCs t92 (address base 112)
        have e92 : Executes [event base 92] t92 t112 := by
          simpa only [t112, decision, if_true] using branch92
        have f112 : ProtectedFrame s.footprint s.machine t112 := frame_trans f92 (frameSetPCs _ _ _)
        have pc112 : t112.regs.get? .PC = some (address base 112) := atSetPCs _ _
        have path : route p.bytes = .edHead := by simp [preview, wordRoute, n10, n5, ehcmp]
        refine ⟨t112, ?_, ⟨f112, pc112, ?_, ?_⟩, rfl⟩
        · rw [trace, path]
          exact e0.append (e4.append (e8.append (e12.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92)))))))))
        · simpa [t112, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
        · rw [reference_correct, routeValue, path]
          simp [t112, t92, t88, t84, t80, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
    · have decision : (n != 5#64) = true := bne_iff_ne.mpr short5
      let t112 := setPCs t76 (address base 112)
      have e76 : Executes [event base 76] t76 t112 := by
        simpa only [t112, decision, if_true] using branch76
      have f112 : ProtectedFrame s.footprint s.machine t112 := frame_trans f76 (frameSetPCs _ _ _)
      have pc112 : t112.regs.get? .PC = some (address base 112) := atSetPCs _ _
      have n5 : n.toNat ≠ 5 := fun e => short5 (BitVec.eq_of_toNat_eq e)
      have path : route p.bytes = .wrongLength := by simp [preview, wordRoute, n10, n5]
      refine ⟨t112, ?_, ⟨f112, pc112, ?_, ?_⟩, rfl⟩
      · rw [trace, path]
        exact e0.append (e4.append (e8.append (e12.append (e72.append (e76)))))
      · simpa [t112, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
      · rw [reference_correct, routeValue, path]
        simp [t112, t76, t72, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]

private theorem finish {l s t} (h : Loaded l s) (value : Address) (ready : Ready l s t value) :
    ∃ u, Executes [writeAt l.actualEntry 112 s.output 8, event l.actualEntry 116, event l.actualEntry 120] t u ∧
      ProtectedFrame s.footprint s.machine u ∧ u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .x10 = some 0 ∧ u.mem = (patchWord t (s.physicalAt s.output) value).mem := by
  let staged := put t .nextPC (address l.actualEntry 116)
  let a := put (patchWord staged (s.physicalAt s.output) value) .PC (address l.actualEntry 116)
  let b := advance a .x10 0 (address l.actualEntry 120)
  let u := setPCs b (callReturn l)
  have ea : Executes [writeAt l.actualEntry 112 s.output 8] t a :=
    stepStore h value ready.frame ready.pc ready.out ready.number
  have fa : ProtectedFrame s.footprint s.machine a := by
    apply frame_trans ready.frame
    apply frame_trans (frame_put s.footprint t .nextPC (address l.actualEntry 116) (by simp [ScratchRegister]))
    apply frame_trans (frame_patchWord s.footprint staged (s.physicalAt s.output) value h.outputUnprotected)
    exact frame_put _ _ _ _ (by simp [ScratchRegister])
  have eb : Executes [event l.actualEntry 116] a b :=
    stepAdd h .at116 rfl fa (read_put _ _ _) 0 rfl
  have fb : ProtectedFrame s.footprint s.machine b :=
    frame_trans fa (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have eu : Executes [event l.actualEntry 120] b u := stepReturn h fb (atAdvance _ _ _ _)
  have fu : ProtectedFrame s.footprint s.machine u := frame_trans fb (frameSetPCs _ _ _)
  refine ⟨u, ea.append (eb.append eu), fu, atSetPCs _ _, ?_, ?_⟩
  · simp [u, b, setPCs, advance, put, Std.ExtDHashMap.get?_insert]
  · rfl

private def ordinary (base : Address) := sites.map (address base)

private theorem traceSafe (p : Public) (g : EntryGeometry .linuxRV p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent .linuxRV)).Contains e.pc ∧
      AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ ordinary p.entry := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite .linuxRV sites r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite .linuxRV sites r i)) = true := by
      cases r <;> decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  simpa [ordinary] using
    approved_observation p g loc (approved _ loc hloc)

private theorem suffixTrace (p : Public) :
    (trace p).drop ((trace p).length - 3) =
      [writeAt p.entry 112 p.output 8, event p.entry 116, event p.entry 120] := by
  unfold trace
  cases route p.bytes <;> rfl

private theorem modelExec {l s} (h : Loaded l s) :
    ∃ t, registered.run l s (trace (key l s)) t ∧
      t.machine.regs.get? .x10 = some 0 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧
      t.machine.mem = (patchWord s.machine (s.physicalAt s.output) (reference (key l s).bytes).2).mem := by
  let p := key l s
  obtain ⟨ready, body, done, bodyMem⟩ := leaves h
  obtain ⟨endState, suffix, frame, pc, status, mem⟩ :=
    finish h (reference p.bytes).2 done
  refine ⟨{s with machine := endState}, ⟨⟨endState, rfl, ?_, pc⟩, ?_⟩, status, frame, ?_⟩
  · have joined := body.append suffix
    change Executes ((trace p).take ((trace p).length - 3) ++
      [writeAt p.entry 112 p.output 8, event p.entry 116, event p.entry 120])
      s.machine endState at joined
    rw [← suffixTrace p, List.take_append_drop] at joined
    exact joined
  · intro e member equal
    exact h.returnOutside (equal ▸ (traceSafe _ h.geometry e member).1)
  · rw [mem]
    have states : {ready with mem := s.machine.mem} = ready := by
      cases ready
      simp_all
    rw [← states]
    rfl

private theorem storeRead (s t : Guest) (v : Address)
    (same : t.physicalAt = s.physicalAt)
    (mem : t.machine.mem = (patchWord s.machine (s.physicalAt s.output) v).mem)
    (physical : ∀ j < 8, s.physicalAt (address s.output j) = address (s.physicalAt s.output) j) :
    word t s.output = v := by
  have read (j : Nat) (hj : j < 8) :
      before t (address s.output j) = (v >>> (8*j)).setWidth 8 := by
    unfold before
    rw [same, physical j hj, mem]
    exact congrArg (fun o => Option.getD o 0) (patchWord_byte s.machine _ _ j hj)
  let mapping := t.mapping
  change mappedBytes mapping s.output 8 = _
  have zero : s.output = address s.output 0 := by simp [address]
  conv => lhs; arg 2; rw [zero]
  simp only [mappedBytes, mapping, Guest.mapping, addressNext]
  rw [read 0 (by decide), read 1 (by decide), read 2 (by decide), read 3 (by decide),
    read 4 (by decide), read 5 (by decide), read 6 (by decide), read 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

private theorem storeOther (s t : Guest) (v : Address)
    (same : t.physicalAt = s.physicalAt)
    (mem : t.machine.mem = (patchWord s.machine (s.physicalAt s.output) v).mem)
    (apart : ∀ a, ¬ (region s.output 8).Contains a →
      ∀ j < 8, s.physicalAt a ≠ address (s.physicalAt s.output) j) :
    ∀ a, ¬ (region s.output 8).Contains a → before t a = before s a := by
  intro a outside
  unfold before
  rw [same, mem, patchWord_outside]
  intro j hj eq
  exact apart a outside j hj (BitVec.eq_of_toNat_eq eq)

theorem linux_equal : LinuxExpected := by
  have result {l s t events} (h : Loaded l s) (run : registered.run l s events t) :
      t.physicalAt = s.physicalAt ∧ t.machine.regs.get? .x10 = some 0 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧
      t.machine.mem = (patchWord s.machine (s.physicalAt s.output) (reference (key l s).bytes).2).mem ∧
      events = trace (key l s) := by
    obtain ⟨u, known, status, frame, mem⟩ := modelExec h
    obtain ⟨⟨m, rfl, exec, pc⟩, first⟩ := run
    obtain ⟨⟨m', eq, exec', pc'⟩, first'⟩ := known
    obtain ⟨sameTrace, rfl⟩ := exec.unique exec' pc pc' first first'
    subst u
    exact ⟨rfl, status, frame, mem, sameTrace⟩
  apply completed registered
  · intro l s t h run
    have r := (result h run).2.1
    change (t.machine.regs.get? .x10).getD 0 = 0
    rw [r]
    rfl
  · intro l s t h run
    obtain ⟨same, _, frame, mem, _⟩ := result h run
    exact ⟨storeRead s t _ same mem h.physicalOutput,
      storeOther s t _ same mem h.outputNoSynonym, frame⟩
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe (key l s) h.geometry e member
    exact ⟨code, read, write⟩
  · intro l s t h run
    have frame := (result h run).2.2.1.1
    obtain ⟨⟨m, hm, _, pc⟩, _⟩ := run
    exact ⟨by rw [hm]; exact pc, frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec h
      exact ⟨t, run⟩
    · intro l s h
      change (trace (key l s)).length ≤ 23
      unfold trace
      rw [List.length_map]
      cases route (key l s).bytes <;> decide
  · intro l s t events h run
    exact (result h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    have pc := (traceSafe (key l s) h.geometry e member).2.2.2
    exact if_pos (show e.pc ∈ ordinary l.actualEntry from pc)

end Quic.CertAlg.RISCV64
