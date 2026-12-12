import Proofs.QuicExtUnderstoodRISCV64Steps
import Proofs.QuicExtUnderstoodReference
import Proofs.QuicExtUnderstoodBaseline

set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

noncomputable section
namespace Quic.ExtUnderstood.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem addressNext (p : Address) (i : Nat) :
    address p i + 1#64 = address p (i+1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private structure Ready (l : Load .linuxRV) (s : Guest) (t : RAMMachine)
    (value : Address) : Prop where
  frame : ProtectedFrame s.footprint s.machine t
  pc : t.regs.get? .PC = some (address l.actualEntry 68)
  out : t.regs.get? .x12 = some s.output
  number : t.regs.get? .x10 = some value

private theorem rejected {l s t} (h : Loaded l s)
    (frame : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 66))
    (out : t.regs.get? .x12 = some s.output) :
    ∃ u, Executes [event l.actualEntry 66] t u ∧ Ready l s u 0 ∧ u.mem = t.mem := by
  let u := advance t .x10 0 (address l.actualEntry 68)
  refine ⟨u, stepAdd h .reject rfl frame pc 0 rfl,
    ⟨frame_trans frame (frameAdvance _ _ _ _ _ (by simp [ScratchRegister])),
    atAdvance _ _ _ _, ?_, ?_⟩, rfl⟩
  · simpa [u, advance, put, Std.ExtDHashMap.get?_insert] using out
  · simp [u, advance, put, Std.ExtDHashMap.get?_insert]

private theorem leaves {l s} (h : Loaded l s) :
    let p := key l s
    ∃ t, Executes ((trace p).take ((trace p).length - 3)) s.machine t ∧
      Ready l s t (reference p.bytes).2 ∧ t.mem = s.machine.mem := by
  let p := key l s
  let base := l.actualEntry
  let n := mappedBytes s.mapping s.countPointer 8
  let x := s.mapping.byteAt (address s.span 0)
  let y := s.mapping.byteAt (address s.span 1)
  let z := s.mapping.byteAt (address s.span 2)
  let a2 := advance s.machine .x11 n (address base 2)
  have f2 : ProtectedFrame s.footprint s.machine a2 := frameAdvance _ _ _ _ _ (by simp [ScratchRegister])
  have e0 : Executes [readAt base 0 s.countPointer 8] s.machine a2 := stepLengthLoad h
  let a4 := advance a2 .x5 (3) (address base 4)
  have e2 : Executes [event base 2] a2 a4 :=
    stepAdd h .length rfl f2 (atAdvance _ _ _ _) 0 rfl
  have f4 : ProtectedFrame s.footprint s.machine a4 :=
    frame_trans f2 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have length : a4.regs.get? .x11 = some n := by
    simp [a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
  have branch4 := stepCount h n f4 (atAdvance _ _ _ _) length (by simp [a4, advance, put, Std.ExtDHashMap.get?_insert])
  have size : p.bytes.length = n.toNat := slice_length _ _ _
  by_cases hn : n = 3
  · have nd : (n != 3) = false := by simp [hn]
    have n3 : s.count = 3 := by change n.toNat = 3; rw [hn]; decide
    have preview : p.bytes = [UInt8.ofBitVec x, UInt8.ofBitVec y, UInt8.ofBitVec z] := by
      change slice s.mapping.byteAt s.span s.count = _
      rw [n3, slice_three]
      dsimp only [x, y, z]
      rw [show address s.span 0 = s.span by simp [address]]
    have path := preview ▸ route_three x y z
    let a8 := setPCs a4 (address base 8)
    have e4 : Executes [event base 4] a4 a8 := by
      simpa only [a8, nd, Bool.false_eq_true, if_false] using branch4
    have f8 : ProtectedFrame s.footprint s.machine a8 := frame_trans f4 (frameSetPCs _ _ _)
    have inp : a8.regs.get? .x10 = some s.span := by
      simpa [a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
    let a12 := advance a8 .x13 (x.zeroExtend 64) (address base 12)
    have e8 : Executes [readAt base 8 (address s.span 0) 1] a8 a12 :=
      stepByte0 h (by omega) f8 (atSetPCs _ _) inp
    have f12 : ProtectedFrame s.footprint s.machine a12 :=
      frame_trans f8 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    let a16 := advance a12 .x5 (85) (address base 16)
    have e12 : Executes [event base 12] a12 a16 :=
      stepAdd h .first rfl f12 (atAdvance _ _ _ _) 0 rfl
    have f16 : ProtectedFrame s.footprint s.machine a16 :=
      frame_trans f12 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
    have src16 : a16.regs.get? .x13 = some (x.zeroExtend 64) := by
      simp [a16, a12, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
    have branch16 := stepFirst h _ f16 (atAdvance _ _ _ _) src16
      (by simp [a16, advance, put, Std.ExtDHashMap.get?_insert])
    by_cases hx : x = 85#8
    · have cd : (x.zeroExtend 64 != 85) = false := by simp [hx]
      let a20 := setPCs a16 (address base 20)
      have e16 : Executes [event base 16] a16 a20 := by
        simpa only [a20, cd, Bool.false_eq_true, if_false] using branch16
      have f20 : ProtectedFrame s.footprint s.machine a20 := frame_trans f16 (frameSetPCs _ _ _)
      have inp : a20.regs.get? .x10 = some s.span := by
        simpa [a20, a16, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
      let a24 := advance a20 .x13 (y.zeroExtend 64) (address base 24)
      have e20 : Executes [readAt base 20 (address s.span 1) 1] a20 a24 :=
        stepByte1 h (by omega) f20 (atSetPCs _ _) inp
      have f24 : ProtectedFrame s.footprint s.machine a24 :=
        frame_trans f20 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      let a26 := advance a24 .x5 (29) (address base 26)
      have e24 : Executes [event base 24] a24 a26 :=
        stepAdd h .second rfl f24 (atAdvance _ _ _ _) 0 rfl
      have f26 : ProtectedFrame s.footprint s.machine a26 :=
        frame_trans f24 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
      have src26 : a26.regs.get? .x13 = some (y.zeroExtend 64) := by
        simp [a26, a24, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
      have branch26 := stepSecond h _ f26 (atAdvance _ _ _ _) src26
        (by simp [a26, advance, put, Std.ExtDHashMap.get?_insert])
      by_cases hy : y = 29#8
      · have cd : (y.zeroExtend 64 != 29) = false := by simp [hy]
        let a30 := setPCs a26 (address base 30)
        have e26 : Executes [event base 26] a26 a30 := by
          simpa only [a30, cd, Bool.false_eq_true, if_false] using branch26
        have f30 : ProtectedFrame s.footprint s.machine a30 := frame_trans f26 (frameSetPCs _ _ _)
        have inp : a30.regs.get? .x10 = some s.span := by
          simpa [a30, a26, a24, a20, a16, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atSpan
        let a34 := advance a30 .x13 (z.zeroExtend 64) (address base 34)
        have e30 : Executes [readAt base 30 (address s.span 2) 1] a30 a34 :=
          stepByte2 h (by omega) f30 (atSetPCs _ _) inp
        have f34 : ProtectedFrame s.footprint s.machine a34 :=
          frame_trans f30 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        let a38 := advance a34 .x5 (37) (address base 38)
        have e34 : Executes [event base 34] a34 a38 :=
          stepAdd h .limit rfl f34 (atAdvance _ _ _ _) 0 rfl
        have f38 : ProtectedFrame s.footprint s.machine a38 :=
          frame_trans f34 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
        have src38 : a38.regs.get? .x13 = some (z.zeroExtend 64) := by
          simp [a38, a34, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
        have branch38 := stepHigh h _ f38 (atAdvance _ _ _ _) src38
          (by simp [a38, advance, put, Std.ExtDHashMap.get?_insert])
        by_cases hz : 37 < z.toNat
        · have zd : (decide (37 < (z.zeroExtend 64).toNat)) = true := by
            have hlt := z.isLt
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show z.toNat < 2^64 by omega), hz]
          have routeEq : route p.bytes = .highSuffix := by rw [path]; simp [route3, hx, hy, hz]
          have value : (reference p.bytes).2 = 0 := by
            rw [preview, reference_bytes, if_neg]
            · rintro ⟨_, _, k⟩
              rcases k with eq | eq | eq | eq | eq | eq <;> rw [eq] at hz <;> contradiction
          let stop := setPCs a38 (address base 66)
          have jump : Executes [event base 38] a38 stop := by
            simpa only [stop, zd, if_true] using branch38
          have output : stop.regs.get? .x12 = some s.output := by
            simpa [stop, a38, a34, a30, a26, a24, a20, a16, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
          obtain ⟨last, zero, ready, mem⟩ := rejected h (frame_trans f38 (frameSetPCs _ _ _)) (atSetPCs _ _) output
          refine ⟨last, ?_, ?_, mem⟩
          · rw [trace, routeEq]
            exact e0.append (e2.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e26.append (e30.append (e34.append (jump.append zero)))))))))))
          · rw [value]
            exact ready
        · have zd : (decide (37 < (z.zeroExtend 64).toNat)) = false := by
            have hlt := z.isLt
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show z.toNat < 2^64 by omega), hz]
          let a42 := setPCs a38 (address base 42)
          have e38 : Executes [event base 38] a38 a42 := by
            simpa only [a42, zd, Bool.false_eq_true, if_false] using branch38
          have f42 : ProtectedFrame s.footprint s.machine a42 := frame_trans f38 (frameSetPCs _ _ _)
          let a44 := advance a42 .x14 (1) (address base 44)
          have e42 : Executes [event base 42] a42 a44 :=
            stepAdd h .one rfl f42 (atSetPCs _ _) 0 rfl
          have f44 : ProtectedFrame s.footprint s.machine a44 :=
            frame_trans f42 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          have zs : a44.regs.get? .x13 = some (z.zeroExtend 64) := by
            simp [a44, a42, a38, a34, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
          let shifted := 1#64 <<< (z.zeroExtend 64 &&& 63)
          let a48 := advance a44 .x14 (shifted) (address base 48)
          have e44 : Executes [event base 44] a44 a48 :=
            stepTestBit h z f44 (atAdvance _ _ _ _) zs (by simp [a44, advance, put, Std.ExtDHashMap.get?_insert])
          have f48 : ProtectedFrame s.footprint s.machine a48 :=
            frame_trans f44 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          let a52 := advance a48 .x15 (0xa00000) (address base 52)
          have e48 : Executes [event base 48] a48 a52 :=
            stepMaskHigh h f48 (atAdvance _ _ _ _)
          have f52 : ProtectedFrame s.footprint s.machine a52 :=
            frame_trans f48 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          let staged := put a52 .nextPC (address base 56)
          have a15 : staged.regs.get? .x15 = some (0xa00000#64) := by
            simp [staged, a52, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
          have rx : (rX_bits (r 15)).run staged = .ok 0xa00000 staged := by
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ a15]
          let a56 := advance a52 .x15 (0xa0002b) (address base 56)
          have e52 : Executes [event base 52] a52 a56 :=
            stepAdd h .mask rfl f52 (atAdvance _ _ _ _) 0xa00000 rx
          have f56 : ProtectedFrame s.footprint s.machine a56 :=
            frame_trans f52 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          let a58 := advance a56 .x15 (0x28000ac000) (address base 58)
          have e56 : Executes [event base 56] a56 a58 :=
            stepMaskShift h f56 (atAdvance _ _ _ _) (by simp [a56, advance, put, Std.ExtDHashMap.get?_insert])
          have f58 : ProtectedFrame s.footprint s.machine a58 :=
            frame_trans f56 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          let masked := shifted &&& 0x28000ac000
          let a60 := advance a58 .x14 (masked) (address base 60)
          have e58 : Executes [event base 58] a58 a60 :=
            stepTestMask h shifted f58 (atAdvance _ _ _ _)
            (by simp [a58, a56, a52, a48, advance, put, Std.ExtDHashMap.get?_insert])
            (by simp [a58, advance, put, Std.ExtDHashMap.get?_insert])
          have f60 : ProtectedFrame s.footprint s.machine a60 :=
            frame_trans f58 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          let flag : Address := if masked ≠ 0 then 1 else 0
          let a64 := advance a60 .x10 (flag) (address base 64)
          have e60 : Executes [event base 60] a60 a64 :=
            stepFlag h masked f60 (atAdvance _ _ _ _) (by simp [a60, advance, put, Std.ExtDHashMap.get?_insert])
          have f64 : ProtectedFrame s.footprint s.machine a64 :=
            frame_trans f60 (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
          let a68 := setPCs a64 (address base 68)
          have e64 : Executes [event base 64] a64 a68 := stepJump h f64 (atAdvance _ _ _ _)
          have f68 : ProtectedFrame s.footprint s.machine a68 := frame_trans f64 (frameSetPCs _ _ _)
          have out : a68.regs.get? .x12 = some s.output := by
            simpa [a68, a64, a60, a58, a56, a52, a48, a44, a42, a38, a34, a30, a26, a24, a20, a16, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
          have value : flag = (reference p.bytes).2 := by
            rw [preview, reference_bytes]
            simp only [show x = 85 from hx, show y = 29 from hy, true_and]
            exact mask_evaluates z (by change z.toNat ≤ 37; omega)
          refine ⟨a68, ?_, ⟨f68, atSetPCs _ _, out, ?_⟩, rfl⟩
          · rw [trace, path, show route3 x y z = .mask by simp [route3, hx, hy, hz]]
            exact e0.append (e2.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (e26.append (e30.append (e34.append (e38.append (e42.append (e44.append (e48.append (e52.append (e56.append (e58.append (e60.append (e64)))))))))))))))))))
          · rw [← value]
            simp [a68, a64, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
      · have cd : (y.zeroExtend 64 != 29) = true := by
          apply bne_iff_ne.mpr
          intro eq
          apply hy
          exact BitVec.eq_of_toNat_eq (by
            have hlt := y.isLt
            have value := congrArg BitVec.toNat eq
            simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show y.toNat < 2^64 by omega)] using value)
        have routeEq : route p.bytes = .wrongSecond := by rw [path]; simp [route3, hx, hy]
        have flag : (reference p.bytes).2 = 0 := by rw [preview, reference_bytes]; simp [hy]
        let stop := setPCs a26 (address base 66)
        have jump : Executes [event base 26] a26 stop := by
          simpa only [stop, cd, if_true] using branch26
        have output : stop.regs.get? .x12 = some s.output := by
          simpa [stop, a26, a24, a20, a16, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
        obtain ⟨last, zero, ready, mem⟩ := rejected h (frame_trans f26 (frameSetPCs _ _ _)) (atSetPCs _ _) output
        refine ⟨last, ?_, ?_, mem⟩
        · rw [trace, routeEq]
          exact e0.append (e2.append (e4.append (e8.append (e12.append (e16.append (e20.append (e24.append (jump.append zero))))))))
        · rw [flag]
          exact ready
    · have cd : (x.zeroExtend 64 != 85) = true := by
        apply bne_iff_ne.mpr
        intro eq
        apply hx
        exact BitVec.eq_of_toNat_eq (by
          have hlt := x.isLt
          have value := congrArg BitVec.toNat eq
          simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega)] using value)
      have routeEq : route p.bytes = .wrongFirst := by rw [path]; simp [route3, hx]
      have flag : (reference p.bytes).2 = 0 := by rw [preview, reference_bytes]; simp [hx]
      let stop := setPCs a16 (address base 66)
      have jump : Executes [event base 16] a16 stop := by
        simpa only [stop, cd, if_true] using branch16
      have output : stop.regs.get? .x12 = some s.output := by
        simpa [stop, a16, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
      obtain ⟨last, zero, ready, mem⟩ := rejected h (frame_trans f16 (frameSetPCs _ _ _)) (atSetPCs _ _) output
      refine ⟨last, ?_, ?_, mem⟩
      · rw [trace, routeEq]
        exact e0.append (e2.append (e4.append (e8.append (e12.append (jump.append zero)))))
      · rw [flag]
        exact ready
  · have notSize : p.bytes.length ≠ 3 := by
      rw [size]
      exact fun e => hn (BitVec.eq_of_toNat_eq e)
    obtain ⟨path, flag⟩ := wrong_length p.bytes notSize
    have nd : (n != 3) = true := by simpa [bne_iff_ne] using hn
    let stop := setPCs a4 (address base 66)
    have jump : Executes [event base 4] a4 stop := by
      simpa only [stop, nd, if_true] using branch4
    have output : stop.regs.get? .x12 = some s.output := by
      simpa [stop, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert] using h.atOutput
    obtain ⟨last, zero, ready, mem⟩ := rejected h (frame_trans f4 (frameSetPCs _ _ _)) (atSetPCs _ _) output
    refine ⟨last, ?_, ?_, mem⟩
    · rw [trace, path]
      exact e0.append (e2.append (jump.append zero))
    · rw [flag]
      exact ready

private theorem finish {l s t} (h : Loaded l s) (value : Address) (ready : Ready l s t value) :
    ∃ u, Executes [writeAt l.actualEntry 68 s.output 8, event l.actualEntry 70, event l.actualEntry 72] t u ∧
      ProtectedFrame s.footprint s.machine u ∧ u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .x10 = some 0 ∧ u.mem = (patchWord t (s.physicalAt s.output) value).mem := by
  let staged := put t .nextPC (address l.actualEntry 70)
  let a := put (patchWord staged (s.physicalAt s.output) value) .PC (address l.actualEntry 70)
  let b := advance a .x10 0 (address l.actualEntry 72)
  let u := setPCs b (callReturn l)
  have ea : Executes [writeAt l.actualEntry 68 s.output 8] t a :=
    stepStore h value ready.frame ready.pc ready.out ready.number
  have fa : ProtectedFrame s.footprint s.machine a := by
    apply frame_trans ready.frame
    apply frame_trans (frame_put s.footprint t .nextPC (address l.actualEntry 70) (by simp [ScratchRegister]))
    apply frame_trans (frame_patchWord s.footprint staged (s.physicalAt s.output) value h.outputUnprotected)
    exact frame_put _ _ _ _ (by simp [ScratchRegister])
  have eb : Executes [event l.actualEntry 70] a b :=
    stepAdd h .status rfl fa (read_put _ _ _) 0 rfl
  have fb : ProtectedFrame s.footprint s.machine b :=
    frame_trans fa (frameAdvance _ _ _ _ _ (by simp [ScratchRegister]))
  have eu : Executes [event l.actualEntry 72] b u := stepReturn h fb (atAdvance _ _ _ _)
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
      [writeAt p.entry 68 p.output 8, event p.entry 70, event p.entry 72] := by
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
      [writeAt p.entry 68 p.output 8, event p.entry 70, event p.entry 72])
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
  let mapping := {t.mapping with byteAt := before t}
  change mappedBytes mapping s.output 8 = _
  have zero : s.output = address s.output 0 := by simp [address]
  conv => lhs; arg 2; rw [zero]
  simp only [mappedBytes, mapping, addressNext]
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

end Quic.ExtUnderstood.RISCV64
