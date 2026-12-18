import Proofs.QuicCertSpkiRISCV64Steps
import Proofs.QuicCertSpkiReference
import Proofs.QuicCertSpkiBaseline

set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 30000000

noncomputable section
namespace Quic.CertSpki.RISCV64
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
  pc : t.regs.get? .PC = some (address l.actualEntry 192)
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
  let po := mappedBytes s.mapping (address s.span 8) 8
  let pcv := mappedBytes s.mapping (address s.span 16) 8
  let pt := (mappedBytes s.mapping (address s.span 24) 1).zeroExtend 64
  let eh := mappedBytes s.mapping (address s.span 0) 8
  let et := (mappedBytes s.mapping (address s.span 8) 2).zeroExtend 64
  have preview : route p.bytes = wordRoute n.toNat ph po pcv pt eh et := by
    change route (slice s.mapping.byteAt s.span n.toNat) = _
    simpa [packMapped, ph, po, pcv, pt, eh, et, address, BitVec.zeroExtend] using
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
  let t8 := advance t4 .x13 0x0 (address base 8)
  have e4 : Executes [event base 4] t4 t8 :=
    stepAdd h .at4 rfl f4 pc4 0x0 rfl
  have f8 : ProtectedFrame s.footprint s.machine t8 := frame_trans f4 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have pc8 : t8.regs.get? .PC = some (address base 8) := atAdvance _ _ _ _
  let t12 := advance t8 .x6 0x59 (address base 12)
  have e8 : Executes [event base 8] t8 t12 :=
    stepAdd h .at8 rfl f8 pc8 0x0 rfl
  have f12 : ProtectedFrame s.footprint s.machine t12 := frame_trans f8 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have pc12 : t12.regs.get? .PC = some (address base 12) := atAdvance _ _ _ _
  have br12 := branch_12 h n 0x59#64 f12 pc12 (by simp [t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t12, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
  by_cases c0 : n = 0x59#64
  · have d12 : (n != 0x59#64) = false := by simp [c0]
    let t16 := setPCs t12 (address base 16)
    have e12 : Executes [event base 12] t12 t16 := by
      simpa only [t16, d12, Bool.false_eq_true, if_false, if_true] using br12
    have f16 : ProtectedFrame s.footprint s.machine t16 := frame_trans f12 (frameSetPCs _ _ _)
    have pc16 : t16.regs.get? .PC = some (address base 16) := atSetPCs _ _
    have n89 : n.toNat = 89 := by rw [c0]; decide
    have extent89 : s.count = 89 := n89
    let t20 := advance t16 .x7 ph (address base 20)
    have e16 : Executes [readAt base 16 (address s.span 0) 8] t16 t20 :=
      load_16 h (by rw [extent89]; decide) f16 pc16 (by simpa [t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
    have f20 : ProtectedFrame s.footprint s.machine t20 := frame_trans f16 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc20 : t20.regs.get? .PC = some (address base 20) := atAdvance _ _ _ _
    let t24 := advance t20 .x6 0xffffffffe7244000 (address base 24)
    have e20 : Executes [event base 20] t20 t24 :=
      imm_20 h f20 pc20
    have f24 : ProtectedFrame s.footprint s.machine t24 := frame_trans f20 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc24 : t24.regs.get? .PC = some (address base 24) := atAdvance _ _ _ _
    let t28 := advance t24 .x6 0xffffffffe7244315 (address base 28)
    have e24 : Executes [event base 24] t24 t28 :=
      stepAdd h .at24 rfl f24 pc24 0xffffffffe7244000 (readX6Next _ _ _ (by simp [t24, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
    have f28 : ProtectedFrame s.footprint s.machine t28 := frame_trans f24 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc28 : t28.regs.get? .PC = some (address base 28) := atAdvance _ _ _ _
    let t32 := advance t28 .x6 0xffffe72443150000 (address base 32)
    have e28 : Executes [event base 28] t28 t32 :=
      imm_28 h f28 pc28 (by simp [t28, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    have f32 : ProtectedFrame s.footprint s.machine t32 := frame_trans f28 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc32 : t32.regs.get? .PC = some (address base 32) := atAdvance _ _ _ _
    let t36 := advance t32 .x6 0xffffe72443150383 (address base 36)
    have e32 : Executes [event base 32] t32 t36 :=
      stepAdd h .at32 rfl f32 pc32 0xffffe72443150000 (readX6Next _ _ _ (by simp [t32, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
    have f36 : ProtectedFrame s.footprint s.machine t36 := frame_trans f32 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc36 : t36.regs.get? .PC = some (address base 36) := atAdvance _ _ _ _
    let t40 := advance t36 .x6 0xfce48862a0706000 (address base 40)
    have e36 : Executes [event base 36] t36 t40 :=
      imm_36 h f36 pc36 (by simp [t36, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    have f40 : ProtectedFrame s.footprint s.machine t40 := frame_trans f36 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc40 : t40.regs.get? .PC = some (address base 40) := atAdvance _ _ _ _
    let t44 := advance t40 .x6 0xfce48862a0706133 (address base 44)
    have e40 : Executes [event base 40] t40 t44 :=
      stepAdd h .at40 rfl f40 pc40 0xfce48862a0706000 (readX6Next _ _ _ (by simp [t40, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
    have f44 : ProtectedFrame s.footprint s.machine t44 := frame_trans f40 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc44 : t44.regs.get? .PC = some (address base 44) := atAdvance _ _ _ _
    let t48 := advance t44 .x6 0xce48862a07061330 (address base 48)
    have e44 : Executes [event base 44] t44 t48 :=
      imm_44 h f44 pc44 (by simp [t44, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    have f48 : ProtectedFrame s.footprint s.machine t48 := frame_trans f44 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc48 : t48.regs.get? .PC = some (address base 48) := atAdvance _ _ _ _
    have br48 := branch_48 h ph 0xce48862a07061330#64 f48 pc48 (by simp [t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t48, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    by_cases c1 : ph = 0xce48862a07061330#64
    · have d48 : (ph != 0xce48862a07061330#64) = false := by simp [c1]
      let t52 := setPCs t48 (address base 52)
      have e48 : Executes [event base 48] t48 t52 := by
        simpa only [t52, d48, Bool.false_eq_true, if_false, if_true] using br48
      have f52 : ProtectedFrame s.footprint s.machine t52 := frame_trans f48 (frameSetPCs _ _ _)
      have pc52 : t52.regs.get? .PC = some (address base 52) := atSetPCs _ _
      let t56 := advance t52 .x7 po (address base 56)
      have e52 : Executes [readAt base 52 (address s.span 8) 8] t52 t56 :=
        load_52 h (by rw [extent89]; decide) f52 pc52 (by simpa [t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
      have f56 : ProtectedFrame s.footprint s.machine t56 := frame_trans f52 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc56 : t56.regs.get? .PC = some (address base 56) := atAdvance _ _ _ _
      let t60 := advance t56 .x6 0x910c000 (address base 60)
      have e56 : Executes [event base 56] t56 t60 :=
        imm_56 h f56 pc56
      have f60 : ProtectedFrame s.footprint s.machine t60 := frame_trans f56 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc60 : t60.regs.get? .PC = some (address base 60) := atAdvance _ _ _ _
      let t64 := advance t60 .x6 0x910c541 (address base 64)
      have e60 : Executes [event base 60] t60 t64 :=
        stepAdd h .at60 rfl f60 pc60 0x910c000 (readX6Next _ _ _ (by simp [t60, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
      have f64 : ProtectedFrame s.footprint s.machine t64 := frame_trans f60 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc64 : t64.regs.get? .PC = some (address base 64) := atAdvance _ _ _ _
      let t68 := advance t64 .x6 0x48862a080000 (address base 68)
      have e64 : Executes [event base 64] t64 t68 :=
        imm_64 h f64 pc64 (by simp [t64, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      have f68 : ProtectedFrame s.footprint s.machine t68 := frame_trans f64 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc68 : t68.regs.get? .PC = some (address base 68) := atAdvance _ _ _ _
      let t72 := advance t68 .x6 0x48862a080601 (address base 72)
      have e68 : Executes [event base 68] t68 t72 :=
        stepAdd h .at68 rfl f68 pc68 0x48862a080000 (readX6Next _ _ _ (by simp [t68, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
      have f72 : ProtectedFrame s.footprint s.machine t72 := frame_trans f68 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc72 : t72.regs.get? .PC = some (address base 72) := atAdvance _ _ _ _
      let t76 := advance t72 .x6 0x48862a0806010000 (address base 76)
      have e72 : Executes [event base 72] t72 t76 :=
        imm_72 h f72 pc72 (by simp [t72, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      have f76 : ProtectedFrame s.footprint s.machine t76 := frame_trans f72 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc76 : t76.regs.get? .PC = some (address base 76) := atAdvance _ _ _ _
      let t80 := advance t76 .x6 0x48862a080601023d (address base 80)
      have e76 : Executes [event base 76] t76 t80 :=
        stepAdd h .at76 rfl f76 pc76 0x48862a0806010000 (readX6Next _ _ _ (by simp [t76, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
      have f80 : ProtectedFrame s.footprint s.machine t80 := frame_trans f76 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc80 : t80.regs.get? .PC = some (address base 80) := atAdvance _ _ _ _
      have br80 := branch_80 h po 0x48862a080601023d#64 f80 pc80 (by simp [t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t80, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      by_cases c2 : po = 0x48862a080601023d#64
      · have d80 : (po != 0x48862a080601023d#64) = false := by simp [c2]
        let t84 := setPCs t80 (address base 84)
        have e80 : Executes [event base 80] t80 t84 := by
          simpa only [t84, d80, Bool.false_eq_true, if_false, if_true] using br80
        have f84 : ProtectedFrame s.footprint s.machine t84 := frame_trans f80 (frameSetPCs _ _ _)
        have pc84 : t84.regs.get? .PC = some (address base 84) := atSetPCs _ _
        let t88 := advance t84 .x7 pcv (address base 88)
        have e84 : Executes [readAt base 84 (address s.span 16) 8] t84 t88 :=
          load_84 h (by rw [extent89]; decide) f84 pc84 (by simpa [t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
        have f88 : ProtectedFrame s.footprint s.machine t88 := frame_trans f84 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc88 : t88.regs.get? .PC = some (address base 88) := atAdvance _ _ _ _
        let t92 := advance t88 .x6 0x420000 (address base 92)
        have e88 : Executes [event base 88] t88 t92 :=
          imm_88 h f88 pc88
        have f92 : ProtectedFrame s.footprint s.machine t92 := frame_trans f88 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc92 : t92.regs.get? .PC = some (address base 92) := atAdvance _ _ _ _
        let t96 := advance t92 .x6 0x420307 (address base 96)
        have e92 : Executes [event base 92] t92 t96 :=
          stepAdd h .at92 rfl f92 pc92 0x420000 (readX6Next _ _ _ (by simp [t92, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
        have f96 : ProtectedFrame s.footprint s.machine t96 := frame_trans f92 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc96 : t96.regs.get? .PC = some (address base 96) := atAdvance _ _ _ _
        let t100 := advance t96 .x6 0x1080c1c0000 (address base 100)
        have e96 : Executes [event base 96] t96 t100 :=
          imm_96 h f96 pc96 (by simp [t96, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
        have f100 : ProtectedFrame s.footprint s.machine t100 := frame_trans f96 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc100 : t100.regs.get? .PC = some (address base 100) := atAdvance _ _ _ _
        let t104 := advance t100 .x6 0x1080c1c040d (address base 104)
        have e100 : Executes [event base 100] t100 t104 :=
          stepAdd h .at100 rfl f100 pc100 0x1080c1c0000 (readX6Next _ _ _ (by simp [t100, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
        have f104 : ProtectedFrame s.footprint s.machine t104 := frame_trans f100 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc104 : t104.regs.get? .PC = some (address base 104) := atAdvance _ _ _ _
        let t108 := advance t104 .x6 0x42030701034000 (address base 108)
        have e104 : Executes [event base 104] t104 t108 :=
          imm_104 h f104 pc104 (by simp [t104, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
        have f108 : ProtectedFrame s.footprint s.machine t108 := frame_trans f104 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc108 : t108.regs.get? .PC = some (address base 108) := atAdvance _ _ _ _
        let t112 := advance t108 .x6 0x42030701033dce (address base 112)
        have e108 : Executes [event base 108] t108 t112 :=
          stepAdd h .at108 rfl f108 pc108 0x42030701034000 (readX6Next _ _ _ (by simp [t108, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
        have f112 : ProtectedFrame s.footprint s.machine t112 := frame_trans f108 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc112 : t112.regs.get? .PC = some (address base 112) := atAdvance _ _ _ _
        have br112 := branch_112 h pcv 0x42030701033dce#64 f112 pc112 (by simp [t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t112, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
        by_cases c3 : pcv = 0x42030701033dce#64
        · have d112 : (pcv != 0x42030701033dce#64) = false := by simp [c3]
          let t116 := setPCs t112 (address base 116)
          have e112 : Executes [event base 112] t112 t116 := by
            simpa only [t116, d112, Bool.false_eq_true, if_false, if_true] using br112
          have f116 : ProtectedFrame s.footprint s.machine t116 := frame_trans f112 (frameSetPCs _ _ _)
          have pc116 : t116.regs.get? .PC = some (address base 116) := atSetPCs _ _
          let t120 := advance t116 .x7 pt (address base 120)
          have e116 : Executes [readAt base 116 (address s.span 24) 1] t116 t120 :=
            load_116 h (by rw [extent89]; decide) f116 pc116 (by simpa [t116, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
          have f120 : ProtectedFrame s.footprint s.machine t120 := frame_trans f116 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          have pc120 : t120.regs.get? .PC = some (address base 120) := atAdvance _ _ _ _
          let t124 := advance t120 .x6 0x4 (address base 124)
          have e120 : Executes [event base 120] t120 t124 :=
            stepAdd h .at120 rfl f120 pc120 0x0 rfl
          have f124 : ProtectedFrame s.footprint s.machine t124 := frame_trans f120 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          have pc124 : t124.regs.get? .PC = some (address base 124) := atAdvance _ _ _ _
          have br124 := branch_124 h pt 0x4#64 f124 pc124 (by simp [t124, t120, t116, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t124, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
          by_cases c4 : pt = 0x4#64
          · have d124 : (pt != 0x4#64) = false := by simp [c4]
            let t128 := setPCs t124 (address base 128)
            have e124 : Executes [event base 124] t124 t128 := by
              simpa only [t128, d124, Bool.false_eq_true, if_false, if_true] using br124
            have f128 : ProtectedFrame s.footprint s.machine t128 := frame_trans f124 (frameSetPCs _ _ _)
            have pc128 : t128.regs.get? .PC = some (address base 128) := atSetPCs _ _
            let t132 := advance t128 .x13 0x1 (address base 132)
            have e128 : Executes [event base 128] t128 t132 :=
              stepAdd h .at128 rfl f128 pc128 0x0 rfl
            have f132 : ProtectedFrame s.footprint s.machine t132 := frame_trans f128 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
            have pc132 : t132.regs.get? .PC = some (address base 132) := atAdvance _ _ _ _
            let t192 := setPCs t132 (address base 192)
            have e132 : Executes [event base 132] t132 t192 := stepJump h f132 pc132
            have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f132 (frameSetPCs _ _ _)
            have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
            have path : route p.bytes = .p256 := by simp [preview, wordRoute, n89, c1, c2, c3, c4]
            refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
            · rw [trace, path]
              exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92.append (e96.append (e100.append (e104.append (e108.append (e112.append (e116.append (e120.append (e124.append (e128.append (e132)))))))))))))))))))))))))))))))))
            · simpa [t192, t132, t128, t124, t120, t116, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
            · rw [reference_correct, routeValue, path]
              simp [t192, t132, t128, t124, t120, t116, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
          · have d124 : (pt != 0x4#64) = true := bne_iff_ne.mpr c4
            let t192 := setPCs t124 (address base 192)
            have e124 : Executes [event base 124] t124 t192 := by
              simpa only [t192, d124, Bool.false_eq_true, if_false, if_true] using br124
            have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f124 (frameSetPCs _ _ _)
            have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
            have path : route p.bytes = .p256Tail := by simp [preview, wordRoute, n89, c1, c2, c3, c4]
            refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
            · rw [trace, path]
              exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92.append (e96.append (e100.append (e104.append (e108.append (e112.append (e116.append (e120.append (e124)))))))))))))))))))))))))))))))
            · simpa [t192, t124, t120, t116, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
            · rw [reference_correct, routeValue, path]
              simp [t192, t124, t120, t116, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
        · have d112 : (pcv != 0x42030701033dce#64) = true := bne_iff_ne.mpr c3
          let t192 := setPCs t112 (address base 192)
          have e112 : Executes [event base 112] t112 t192 := by
            simpa only [t192, d112, Bool.false_eq_true, if_false, if_true] using br112
          have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f112 (frameSetPCs _ _ _)
          have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
          have path : route p.bytes = .p256Curve := by simp [preview, wordRoute, n89, c1, c2, c3]
          refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
          · rw [trace, path]
            exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (e72.append (e76.append (e80.append (e84.append (e88.append (e92.append (e96.append (e100.append (e104.append (e108.append (e112))))))))))))))))))))))))))))
          · simpa [t192, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
          · rw [reference_correct, routeValue, path]
            simp [t192, t112, t108, t104, t100, t96, t92, t88, t84, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
      · have d80 : (po != 0x48862a080601023d#64) = true := bne_iff_ne.mpr c2
        let t192 := setPCs t80 (address base 192)
        have e80 : Executes [event base 80] t80 t192 := by
          simpa only [t192, d80, Bool.false_eq_true, if_false, if_true] using br80
        have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f80 (frameSetPCs _ _ _)
        have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
        have path : route p.bytes = .p256Oid := by simp [preview, wordRoute, n89, c1, c2]
        refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
        · rw [trace, path]
          exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48.append (e52.append (e56.append (e60.append (e64.append (e68.append (e72.append (e76.append (e80))))))))))))))))))))
        · simpa [t192, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
        · rw [reference_correct, routeValue, path]
          simp [t192, t80, t76, t72, t68, t64, t60, t56, t52, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
    · have d48 : (ph != 0xce48862a07061330#64) = true := bne_iff_ne.mpr c1
      let t192 := setPCs t48 (address base 192)
      have e48 : Executes [event base 48] t48 t192 := by
        simpa only [t192, d48, Bool.false_eq_true, if_false, if_true] using br48
      have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f48 (frameSetPCs _ _ _)
      have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
      have path : route p.bytes = .p256Head := by simp [preview, wordRoute, n89, c1]
      refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
      · rw [trace, path]
        exact e0.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e28.append (e32.append (e36.append (e40.append (e44.append (e48))))))))))))
      · simpa [t192, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
      · rw [reference_correct, routeValue, path]
        simp [t192, t48, t44, t40, t36, t32, t28, t24, t20, t16, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
  · have d12 : (n != 0x59#64) = true := bne_iff_ne.mpr c0
    let t136 := setPCs t12 (address base 136)
    have e12 : Executes [event base 12] t12 t136 := by
      simpa only [t136, d12, Bool.false_eq_true, if_false, if_true] using br12
    have f136 : ProtectedFrame s.footprint s.machine t136 := frame_trans f12 (frameSetPCs _ _ _)
    have pc136 : t136.regs.get? .PC = some (address base 136) := atSetPCs _ _
    have n89 : n.toNat ≠ 89 := fun e => c0 (BitVec.eq_of_toNat_eq e)
    let t140 := advance t136 .x6 0x2a (address base 140)
    have e136 : Executes [event base 136] t136 t140 :=
      stepAdd h .at136 rfl f136 pc136 0x0 rfl
    have f140 : ProtectedFrame s.footprint s.machine t140 := frame_trans f136 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have pc140 : t140.regs.get? .PC = some (address base 140) := atAdvance _ _ _ _
    have br140 := branch_140 h n 0x2a#64 f140 pc140 (by simp [t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t140, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
    by_cases c5 : n = 0x2a#64
    · have d140 : (n != 0x2a#64) = false := by simp [c5]
      let t144 := setPCs t140 (address base 144)
      have e140 : Executes [event base 140] t140 t144 := by
        simpa only [t144, d140, Bool.false_eq_true, if_false, if_true] using br140
      have f144 : ProtectedFrame s.footprint s.machine t144 := frame_trans f140 (frameSetPCs _ _ _)
      have pc144 : t144.regs.get? .PC = some (address base 144) := atSetPCs _ _
      have n42 : n.toNat = 42 := by rw [c5]; decide
      have extent42 : s.count = 42 := n42
      let t148 := advance t144 .x7 eh (address base 148)
      have e144 : Executes [readAt base 144 (address s.span 0) 8] t144 t148 :=
        load_144 h (by rw [extent42]; decide) f144 pc144 (by simpa [t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
      have f148 : ProtectedFrame s.footprint s.machine t148 := frame_trans f144 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc148 : t148.regs.get? .PC = some (address base 148) := atAdvance _ _ _ _
      let t152 := advance t148 .x6 0x3706000 (address base 152)
      have e148 : Executes [event base 148] t148 t152 :=
        imm_148 h f148 pc148
      have f152 : ProtectedFrame s.footprint s.machine t152 := frame_trans f148 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc152 : t152.regs.get? .PC = some (address base 152) := atAdvance _ _ _ _
      let t156 := advance t152 .x6 0x370652b (address base 156)
      have e152 : Executes [event base 152] t152 t156 :=
        stepAdd h .at152 rfl f152 pc152 0x3706000 (readX6Next _ _ _ (by simp [t152, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
      have f156 : ProtectedFrame s.footprint s.machine t156 := frame_trans f152 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc156 : t156.regs.get? .PC = some (address base 156) := atAdvance _ _ _ _
      let t160 := advance t156 .x6 0x1b832958000 (address base 160)
      have e156 : Executes [event base 156] t156 t160 :=
        imm_156 h f156 pc156 (by simp [t156, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      have f160 : ProtectedFrame s.footprint s.machine t160 := frame_trans f156 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc160 : t160.regs.get? .PC = some (address base 160) := atAdvance _ _ _ _
      let t164 := advance t160 .x6 0x1b832958183 (address base 164)
      have e160 : Executes [event base 160] t160 t164 :=
        stepAdd h .at160 rfl f160 pc160 0x1b832958000 (readX6Next _ _ _ (by simp [t160, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
      have f164 : ProtectedFrame s.footprint s.machine t164 := frame_trans f160 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc164 : t164.regs.get? .PC = some (address base 164) := atAdvance _ _ _ _
      let t168 := advance t164 .x6 0x370652b03060000 (address base 168)
      have e164 : Executes [event base 164] t164 t168 :=
        imm_164 h f164 pc164 (by simp [t164, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      have f168 : ProtectedFrame s.footprint s.machine t168 := frame_trans f164 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc168 : t168.regs.get? .PC = some (address base 168) := atAdvance _ _ _ _
      let t172 := advance t168 .x6 0x370652b03060530 (address base 172)
      have e168 : Executes [event base 168] t168 t172 :=
        stepAdd h .at168 rfl f168 pc168 0x370652b03060000 (readX6Next _ _ _ (by simp [t168, advance, setPCs, put, Std.ExtDHashMap.get?_insert]))
      have f172 : ProtectedFrame s.footprint s.machine t172 := frame_trans f168 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have pc172 : t172.regs.get? .PC = some (address base 172) := atAdvance _ _ _ _
      have br172 := branch_172 h eh 0x370652b03060530#64 f172 pc172 (by simp [t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t172, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
      by_cases c6 : eh = 0x370652b03060530#64
      · have d172 : (eh != 0x370652b03060530#64) = false := by simp [c6]
        let t176 := setPCs t172 (address base 176)
        have e172 : Executes [event base 172] t172 t176 := by
          simpa only [t176, d172, Bool.false_eq_true, if_false, if_true] using br172
        have f176 : ProtectedFrame s.footprint s.machine t176 := frame_trans f172 (frameSetPCs _ _ _)
        have pc176 : t176.regs.get? .PC = some (address base 176) := atSetPCs _ _
        let t180 := advance t176 .x7 et (address base 180)
        have e176 : Executes [readAt base 176 (address s.span 8) 2] t176 t180 :=
          load_176 h (by rw [extent42]; decide) f176 pc176 (by simpa [t176, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan)
        have f180 : ProtectedFrame s.footprint s.machine t180 := frame_trans f176 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc180 : t180.regs.get? .PC = some (address base 180) := atAdvance _ _ _ _
        let t184 := advance t180 .x6 0x21 (address base 184)
        have e180 : Executes [event base 180] t180 t184 :=
          stepAdd h .at180 rfl f180 pc180 0x0 rfl
        have f184 : ProtectedFrame s.footprint s.machine t184 := frame_trans f180 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have pc184 : t184.regs.get? .PC = some (address base 184) := atAdvance _ _ _ _
        have br184 := branch_184 h et 0x21#64 f184 pc184 (by simp [t184, t180, t176, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert]) (by simp [t184, advance, setPCs, put, Std.ExtDHashMap.get?_insert])
        by_cases c7 : et = 0x21#64
        · have d184 : (et != 0x21#64) = false := by simp [c7]
          let t188 := setPCs t184 (address base 188)
          have e184 : Executes [event base 184] t184 t188 := by
            simpa only [t188, d184, Bool.false_eq_true, if_false, if_true] using br184
          have f188 : ProtectedFrame s.footprint s.machine t188 := frame_trans f184 (frameSetPCs _ _ _)
          have pc188 : t188.regs.get? .PC = some (address base 188) := atSetPCs _ _
          let t192 := advance t188 .x13 0x2 (address base 192)
          have e188 : Executes [event base 188] t188 t192 :=
            stepAdd h .at188 rfl f188 pc188 0x0 rfl
          have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f188 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          have pc192 : t192.regs.get? .PC = some (address base 192) := atAdvance _ _ _ _
          have path : route p.bytes = .ed := by simp [preview, wordRoute, n89, n42, c6, c7]
          refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
          · rw [trace, path]
            exact e0.append (e4.append (e8.append (e12.append (e136.append (e140.append (e144.append (e148.append (e152.append (e156.append (e160.append (e164.append (e168.append (e172.append (e176.append (e180.append (e184.append (e188)))))))))))))))))
          · simpa [t192, t188, t184, t180, t176, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
          · rw [reference_correct, routeValue, path]
            simp [t192, t188, t184, t180, t176, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
        · have d184 : (et != 0x21#64) = true := bne_iff_ne.mpr c7
          let t192 := setPCs t184 (address base 192)
          have e184 : Executes [event base 184] t184 t192 := by
            simpa only [t192, d184, Bool.false_eq_true, if_false, if_true] using br184
          have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f184 (frameSetPCs _ _ _)
          have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
          have path : route p.bytes = .edTail := by simp [preview, wordRoute, n89, n42, c6, c7]
          refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
          · rw [trace, path]
            exact e0.append (e4.append (e8.append (e12.append (e136.append (e140.append (e144.append (e148.append (e152.append (e156.append (e160.append (e164.append (e168.append (e172.append (e176.append (e180.append (e184))))))))))))))))
          · simpa [t192, t184, t180, t176, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
          · rw [reference_correct, routeValue, path]
            simp [t192, t184, t180, t176, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
      · have d172 : (eh != 0x370652b03060530#64) = true := bne_iff_ne.mpr c6
        let t192 := setPCs t172 (address base 192)
        have e172 : Executes [event base 172] t172 t192 := by
          simpa only [t192, d172, Bool.false_eq_true, if_false, if_true] using br172
        have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f172 (frameSetPCs _ _ _)
        have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
        have path : route p.bytes = .edHead := by simp [preview, wordRoute, n89, n42, c6]
        refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
        · rw [trace, path]
          exact e0.append (e4.append (e8.append (e12.append (e136.append (e140.append (e144.append (e148.append (e152.append (e156.append (e160.append (e164.append (e168.append (e172)))))))))))))
        · simpa [t192, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
        · rw [reference_correct, routeValue, path]
          simp [t192, t172, t168, t164, t160, t156, t152, t148, t144, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]
    · have d140 : (n != 0x2a#64) = true := bne_iff_ne.mpr c5
      let t192 := setPCs t140 (address base 192)
      have e140 : Executes [event base 140] t140 t192 := by
        simpa only [t192, d140, Bool.false_eq_true, if_false, if_true] using br140
      have f192 : ProtectedFrame s.footprint s.machine t192 := frame_trans f140 (frameSetPCs _ _ _)
      have pc192 : t192.regs.get? .PC = some (address base 192) := atSetPCs _ _
      have n42 : n.toNat ≠ 42 := fun e => c5 (BitVec.eq_of_toNat_eq e)
      have path : route p.bytes = .wrongLength := by simp [preview, wordRoute, n89, n42]
      refine ⟨t192, ?_, ⟨f192, pc192, ?_, ?_⟩, rfl⟩
      · rw [trace, path]
        exact e0.append (e4.append (e8.append (e12.append (e136.append (e140)))))
      · simpa [t192, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
      · rw [reference_correct, routeValue, path]
        simp [t192, t140, t136, t12, t8, t4, t0, advance, setPCs, put, Std.ExtDHashMap.get?_insert, routeKind]

private theorem finish {l s t} (h : Loaded l s) (value : Address) (ready : Ready l s t value) :
    ∃ u, Executes [writeAt l.actualEntry 192 s.output 8, event l.actualEntry 196, event l.actualEntry 200] t u ∧
      ProtectedFrame s.footprint s.machine u ∧ u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .x10 = some 0 ∧ u.mem = (patchWord t (s.physicalAt s.output) value).mem := by
  let staged := put t .nextPC (address l.actualEntry 196)
  let a := put (patchWord staged (s.physicalAt s.output) value) .PC (address l.actualEntry 196)
  let b := advance a .x10 0 (address l.actualEntry 200)
  let u := setPCs b (callReturn l)
  have ea : Executes [writeAt l.actualEntry 192 s.output 8] t a :=
    stepStore h value ready.frame ready.pc ready.out ready.number
  have fa : ProtectedFrame s.footprint s.machine a := by
    apply frame_trans ready.frame
    apply frame_trans (frame_put s.footprint t .nextPC (address l.actualEntry 196) (by simp [ScratchRegister]))
    apply frame_trans (frame_patchWord s.footprint staged (s.physicalAt s.output) value h.outputUnprotected)
    exact frame_put _ _ _ _ (by simp [ScratchRegister])
  have eb : Executes [event l.actualEntry 196] a b :=
    stepAdd h .at196 rfl fa (read_put _ _ _) 0 rfl
  have fb : ProtectedFrame s.footprint s.machine b :=
    frame_trans fa (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have eu : Executes [event l.actualEntry 200] b u := stepReturn h fb (atAdvance _ _ _ _)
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
      [writeAt p.entry 192 p.output 8, event p.entry 196, event p.entry 200] := by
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
      [writeAt p.entry 192 p.output 8, event p.entry 196, event p.entry 200])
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
      change (trace (key l s)).length ≤ 37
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

end Quic.CertSpki.RISCV64
