import Proofs.QuicPbKeyRISCV64Walk

set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.PbKey.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
private theorem wordOfByte (a : BitVec 8) : BitVec.ofNat 64 a.toNat = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private def specMemory (p : Public) (s : Guest) :=
  match p.required.2 with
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

/-- The access trace is built from real fetched Sail steps. Loads precede all
stores, so the live mapping at each load sees exactly the entry bytes. -/
private theorem modelWalk {l s} (h : Loaded l s) :
    ∃ t, Executes (trace (key l s)) s.machine t ∧
      t.regs.get? .PC = some (callReturn l) ∧
      t.regs.get? .x10 = some (key l s).required.1 ∧
      ProtectedFrame s.footprint s.machine t ∧
      t.mem = specMemory (key l s) s := by
  let p := key l s
  let n := word s s.countPointer
  let x := fun j => before s (address s.span j)
  have ex : p.extent = n.toNat := rfl
  have hdr (j : Nat) (hj : j < min n.toNat 4) : byte p.header j = UInt8.ofBitVec (x j) :=
    slice_get _ _ _ _ hj
  have located r (hr : p.route = r) :
      p.required = match r with
        | .accepted => (0, some (BitVec.ofNat 64 (byte p.header 1).toNat, 4,
            BitVec.ofNat 64 (byte p.header 3).toNat))
        | _ => (2, none) := by
    unfold Public.required required
    unfold Public.route at hr
    rw [hr]
    cases r <;> rfl
  change ∃ t, Executes ((traceSites p.route).map (observedAt p)) s.machine t ∧
      t.regs.get? .PC = some (callReturn l) ∧ t.regs.get? .x10 = some p.required.1 ∧
      ProtectedFrame s.footprint s.machine t ∧ t.mem = specMemory p s
  have pc0 : s.machine.regs.get? .PC = some (address l.actualEntry 0) := by
    simpa [address] using h.atPC
  let a2 := advance s.machine .x11 n (address l.actualEntry 2)
  have e0 : Executes [readAt l.actualEntry 0 s.countPointer 8] s.machine a2 :=
    stepLengthLoad h (frame_refl _ _) pc0 rfl h.atCount
  have f2 := frameAdvance s.footprint s.machine .x11 n (address l.actualEntry 2) (by simp [ScratchRegister])
  have subNat (large : ¬ n.toNat < 4) : (n - 4).toNat = n.toNat - 4 := by
    rw [BitVec.toNat_sub]
    have h := n.isLt
    change (2^64 - 4 + n.toNat) % 2^64 = n.toNat - 4
    omega
  let a4 := advance a2 .x16 4 (address l.actualEntry 4)
  have e2 : Executes [event l.actualEntry 2] a2 a4 := by
    have run := stepAdd h .minHeader rfl f2 (read_put _ _ _) 0 rfl
    exact run
  have f4 := frame_trans f2 (frameAdvance s.footprint a2 .x16 4
    (address l.actualEntry 4) (by simp [ScratchRegister]))
  have argA4 : (rX_bits (r 16)).run (put a4 .nextPC (address l.actualEntry 8)) =
      .ok 4 (put a4 .nextPC (address l.actualEntry 8)) := by
    have vReg : a4.regs.get? .x16 = some 4 := by
      simp [a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x16 _ (inStage a4 _ _ _ (by decide) vReg)]
  have argB4 : (rX_bits (r 11)).run (put a4 .nextPC (address l.actualEntry 8)) =
      .ok n (put a4 .nextPC (address l.actualEntry 8)) := by
    have vReg : a4.regs.get? .x11 = some n := by
      simp [a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x11 _ (inStage a4 _ _ _ (by decide) vReg)]
  have branch4 (taken : Bool) (choice : condition .BLTU n 4 = taken) :=
    stepBranch h f4 (i := 4) (target := 66) (a := 16) (b := 11) (delta := 62)
      (by decide) (read_put _ _ _) rfl (by decide) (next _ 4 62)
        4 n argA4 argB4 taken choice
  by_cases short : n.toNat < 4
  · let bad := setPCs a4 (address l.actualEntry 66)
    have e4 : Executes [event l.actualEntry 4] a4 bad :=
      branch4 true (by simp [byteNat, short] <;> omega)
    have frame := frame_trans f4 (frameSetPCs _ a4 (address l.actualEntry 66))
    obtain ⟨last, tail, ret, status, finalFrame, mem⟩ := rejectPath h frame (atSetPCs _ _)
    have path : p.route = .short := by simp [Public.route, route, ex, short]
    refine ⟨last, ?_, ret, ?_, finalFrame, ?_⟩
    · rw [path]
      exact e0.append (e2.append (e4.append (tail)))
    · simpa [located _ path] using status
    · simpa [specMemory, located _ path] using mem
  · let a8 := setPCs a4 (address l.actualEntry 8)
    have e4 : Executes [event l.actualEntry 4] a4 a8 :=
      branch4 false (by simp [byteNat, short] <;> omega)
    have f8 := frame_trans f4 (frameSetPCs _ a4 (address l.actualEntry 8))
    have b0 := hdr 0 (by omega)
    have b1 := hdr 1 (by omega)
    have b2 := hdr 2 (by omega)
    have b3 := hdr 3 (by omega)
    have span8 : a8.regs.get? .x10 = some s.span := by
      simp [a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
    let a12 := advance a8 .x13 ((x 0).setWidth 64) (address l.actualEntry 12)
    have e8 : Executes [readAt l.actualEntry 8 (address s.span 0) 1] a8 a12 := by
      have bound : 0 < s.count := by change 0 < n.toNat; omega
      exact stepHeader0 h bound f8 (read_put _ _ _) rfl span8
    have f12 := frame_trans f8 (frameAdvance s.footprint a8 .x13 ((x 0).setWidth 64)
      (address l.actualEntry 12) (by simp [ScratchRegister]))
    let a14 := advance a12 .x17 8 (address l.actualEntry 14)
    have e12 : Executes [event l.actualEntry 12] a12 a14 := by
      have run := stepAdd h .typeKey rfl f12 (read_put _ _ _) 0 rfl
      exact run
    have f14 := frame_trans f12 (frameAdvance s.footprint a12 .x17 8
      (address l.actualEntry 14) (by simp [ScratchRegister]))
    have argA14 : (rX_bits (r 17)).run (put a14 .nextPC (address l.actualEntry 18)) =
        .ok 8 (put a14 .nextPC (address l.actualEntry 18)) := by
      have vReg : a14.regs.get? .x17 = some 8 := by
        simp [a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x17 _ (inStage a14 _ _ _ (by decide) vReg)]
    have argB14 : (rX_bits (r 13)).run (put a14 .nextPC (address l.actualEntry 18)) =
        .ok ((x 0).setWidth 64) (put a14 .nextPC (address l.actualEntry 18)) := by
      have vReg : a14.regs.get? .x13 = some ((x 0).setWidth 64) := by
        simp [a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x13 _ (inStage a14 _ _ _ (by decide) vReg)]
    have branch14 (taken : Bool) (choice : condition .BNE ((x 0).setWidth 64) 8 = taken) :=
      stepBranch h f14 (i := 14) (target := 66) (a := 17) (b := 13) (delta := 52)
        (by decide) (read_put _ _ _) rfl (by decide) (next _ 14 52)
          8 ((x 0).setWidth 64) argA14 argB14 taken choice
    by_cases kt : (x 0).toNat ≠ 8
    · let bad := setPCs a14 (address l.actualEntry 66)
      have e14 : Executes [event l.actualEntry 14] a14 bad :=
        branch14 true (by simp [byteNat, kt] <;> omega)
      have frame := frame_trans f14 (frameSetPCs _ a14 (address l.actualEntry 66))
      obtain ⟨last, tail, ret, status, finalFrame, mem⟩ := rejectPath h frame (atSetPCs _ _)
      have path : p.route = .typeTag := by simp [Public.route, route, ex, b0, b1, b2, b3, short, kt]
      refine ⟨last, ?_, ret, ?_, finalFrame, ?_⟩
      · rw [path]
        exact e0.append (e2.append (e4.append (e8.append (e12.append (e14.append (tail))))))
      · simpa [located _ path] using status
      · simpa [specMemory, located _ path] using mem
    · let a18 := setPCs a14 (address l.actualEntry 18)
      have e14 : Executes [event l.actualEntry 14] a14 a18 :=
        branch14 false (by simp [byteNat, kt] <;> omega)
      have f18 := frame_trans f14 (frameSetPCs _ a14 (address l.actualEntry 18))
      have span18 : a18.regs.get? .x10 = some s.span := by
        simp [a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
      let a22 := advance a18 .x14 ((x 1).setWidth 64) (address l.actualEntry 22)
      have e18 : Executes [readAt l.actualEntry 18 (address s.span 1) 1] a18 a22 := by
        have bound : 1 < s.count := by change 1 < n.toNat; omega
        exact stepHeader1 h bound f18 (read_put _ _ _) rfl span18
      have f22 := frame_trans f18 (frameAdvance s.footprint a18 .x14 ((x 1).setWidth 64)
        (address l.actualEntry 22) (by simp [ScratchRegister]))
      let a26 := advance a22 .x17 128 (address l.actualEntry 26)
      have e22 : Executes [event l.actualEntry 22] a22 a26 := by
        have run := stepAdd h .varintLimit rfl f22 (read_put _ _ _) 0 rfl
        exact run
      have f26 := frame_trans f22 (frameAdvance s.footprint a22 .x17 128
        (address l.actualEntry 26) (by simp [ScratchRegister]))
      have argA26 : (rX_bits (r 17)).run (put a26 .nextPC (address l.actualEntry 30)) =
          .ok 128 (put a26 .nextPC (address l.actualEntry 30)) := by
        have vReg : a26.regs.get? .x17 = some 128 := by
          simp [a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x17 _ (inStage a26 _ _ _ (by decide) vReg)]
      have argB26 : (rX_bits (r 14)).run (put a26 .nextPC (address l.actualEntry 30)) =
          .ok ((x 1).setWidth 64) (put a26 .nextPC (address l.actualEntry 30)) := by
        have vReg : a26.regs.get? .x14 = some ((x 1).setWidth 64) := by
          simp [a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x14 _ (inStage a26 _ _ _ (by decide) vReg)]
      have branch26 (taken : Bool) (choice : condition .BGEU ((x 1).setWidth 64) 128 = taken) :=
        stepBranch h f26 (i := 26) (target := 66) (a := 17) (b := 14) (delta := 40)
          (by decide) (read_put _ _ _) rfl (by decide) (next _ 26 40)
            128 ((x 1).setWidth 64) argA26 argB26 taken choice
      by_cases kv : 128 ≤ (x 1).toNat
      · let bad := setPCs a26 (address l.actualEntry 66)
        have e26 : Executes [event l.actualEntry 26] a26 bad :=
          branch26 true (by simp [byteNat, kv] <;> omega)
        have frame := frame_trans f26 (frameSetPCs _ a26 (address l.actualEntry 66))
        obtain ⟨last, tail, ret, status, finalFrame, mem⟩ := rejectPath h frame (atSetPCs _ _)
        have path : p.route = .typeVarint := by simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv]
        refine ⟨last, ?_, ret, ?_, finalFrame, ?_⟩
        · rw [path]
          exact e0.append (e2.append (e4.append (e8.append (e12.append (e14.append (e18.append (e22.append (e26.append (tail)))))))))
        · simpa [located _ path] using status
        · simpa [specMemory, located _ path] using mem
      · let a30 := setPCs a26 (address l.actualEntry 30)
        have e26 : Executes [event l.actualEntry 26] a26 a30 :=
          branch26 false (by simp [byteNat, kv] <;> omega)
        have f30 := frame_trans f26 (frameSetPCs _ a26 (address l.actualEntry 30))
        have span30 : a30.regs.get? .x10 = some s.span := by
          simp [a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
        let a34 := advance a30 .x13 ((x 2).setWidth 64) (address l.actualEntry 34)
        have e30 : Executes [readAt l.actualEntry 30 (address s.span 2) 1] a30 a34 := by
          have bound : 2 < s.count := by change 2 < n.toNat; omega
          exact stepHeader2 h bound f30 (read_put _ _ _) rfl span30
        have f34 := frame_trans f30 (frameAdvance s.footprint a30 .x13 ((x 2).setWidth 64)
          (address l.actualEntry 34) (by simp [ScratchRegister]))
        let a36 := advance a34 .x5 18 (address l.actualEntry 36)
        have e34 : Executes [event l.actualEntry 34] a34 a36 := by
          have run := stepAdd h .dataKey rfl f34 (read_put _ _ _) 0 rfl
          exact run
        have f36 := frame_trans f34 (frameAdvance s.footprint a34 .x5 18
          (address l.actualEntry 36) (by simp [ScratchRegister]))
        have argA36 : (rX_bits (r 5)).run (put a36 .nextPC (address l.actualEntry 40)) =
            .ok 18 (put a36 .nextPC (address l.actualEntry 40)) := by
          have vReg : a36.regs.get? .x5 = some 18 := by
            simp [a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x5 _ (inStage a36 _ _ _ (by decide) vReg)]
        have argB36 : (rX_bits (r 13)).run (put a36 .nextPC (address l.actualEntry 40)) =
            .ok ((x 2).setWidth 64) (put a36 .nextPC (address l.actualEntry 40)) := by
          have vReg : a36.regs.get? .x13 = some ((x 2).setWidth 64) := by
            simp [a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x13 _ (inStage a36 _ _ _ (by decide) vReg)]
        have branch36 (taken : Bool) (choice : condition .BNE ((x 2).setWidth 64) 18 = taken) :=
          stepBranch h f36 (i := 36) (target := 66) (a := 5) (b := 13) (delta := 30)
            (by decide) (read_put _ _ _) rfl (by decide) (next _ 36 30)
              18 ((x 2).setWidth 64) argA36 argB36 taken choice
        by_cases dt : (x 2).toNat ≠ 18
        · let bad := setPCs a36 (address l.actualEntry 66)
          have e36 : Executes [event l.actualEntry 36] a36 bad :=
            branch36 true (by simp [byteNat, dt] <;> omega)
          have frame := frame_trans f36 (frameSetPCs _ a36 (address l.actualEntry 66))
          obtain ⟨last, tail, ret, status, finalFrame, mem⟩ := rejectPath h frame (atSetPCs _ _)
          have path : p.route = .dataTag := by simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt]
          refine ⟨last, ?_, ret, ?_, finalFrame, ?_⟩
          · rw [path]
            exact e0.append (e2.append (e4.append (e8.append (e12.append (e14.append (e18.append (e22.append (e26.append (e30.append (e34.append (e36.append (tail))))))))))))
          · simpa [located _ path] using status
          · simpa [specMemory, located _ path] using mem
        · let a40 := setPCs a36 (address l.actualEntry 40)
          have e36 : Executes [event l.actualEntry 36] a36 a40 :=
            branch36 false (by simp [byteNat, dt] <;> omega)
          have f40 := frame_trans f36 (frameSetPCs _ a36 (address l.actualEntry 40))
          have span40 : a40.regs.get? .x10 = some s.span := by
            simp [a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
          let a44 := advance a40 .x15 ((x 3).setWidth 64) (address l.actualEntry 44)
          have e40 : Executes [readAt l.actualEntry 40 (address s.span 3) 1] a40 a44 := by
            have bound : 3 < s.count := by change 3 < n.toNat; omega
            exact stepHeader3 h bound f40 (read_put _ _ _) rfl span40
          have f44 := frame_trans f40 (frameAdvance s.footprint a40 .x15 ((x 3).setWidth 64)
            (address l.actualEntry 44) (by simp [ScratchRegister]))
          have argA44 : (rX_bits (r 17)).run (put a44 .nextPC (address l.actualEntry 48)) =
              .ok 128 (put a44 .nextPC (address l.actualEntry 48)) := by
            have vReg : a44.regs.get? .x17 = some 128 := by
              simp [a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read _ .x17 _ (inStage a44 _ _ _ (by decide) vReg)]
          have argB44 : (rX_bits (r 15)).run (put a44 .nextPC (address l.actualEntry 48)) =
              .ok ((x 3).setWidth 64) (put a44 .nextPC (address l.actualEntry 48)) := by
            have vReg : a44.regs.get? .x15 = some ((x 3).setWidth 64) := by
              simp [a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read _ .x15 _ (inStage a44 _ _ _ (by decide) vReg)]
          have branch44 (taken : Bool) (choice : condition .BGEU ((x 3).setWidth 64) 128 = taken) :=
            stepBranch h f44 (i := 44) (target := 66) (a := 17) (b := 15) (delta := 22)
              (by decide) (read_put _ _ _) rfl (by decide) (next _ 44 22)
                128 ((x 3).setWidth 64) argA44 argB44 taken choice
          by_cases dv : 128 ≤ (x 3).toNat
          · let bad := setPCs a44 (address l.actualEntry 66)
            have e44 : Executes [event l.actualEntry 44] a44 bad :=
              branch44 true (by simp [byteNat, dv] <;> omega)
            have frame := frame_trans f44 (frameSetPCs _ a44 (address l.actualEntry 66))
            obtain ⟨last, tail, ret, status, finalFrame, mem⟩ := rejectPath h frame (atSetPCs _ _)
            have path : p.route = .dataVarint := by simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt, dv]
            refine ⟨last, ?_, ret, ?_, finalFrame, ?_⟩
            · rw [path]
              exact e0.append (e2.append (e4.append (e8.append (e12.append (e14.append (e18.append (e22.append (e26.append (e30.append (e34.append (e36.append (e40.append (e44.append (tail))))))))))))))
            · simpa [located _ path] using status
            · simpa [specMemory, located _ path] using mem
          · let a48 := setPCs a44 (address l.actualEntry 48)
            have e44 : Executes [event l.actualEntry 44] a44 a48 :=
              branch44 false (by simp [byteNat, dv] <;> omega)
            have f48 := frame_trans f44 (frameSetPCs _ a44 (address l.actualEntry 48))
            have addSource48 : (rX_bits (r 11)).run (put a48 .nextPC (address l.actualEntry 50)) =
                .ok n (put a48 .nextPC (address l.actualEntry 50)) := by
              have vReg : a48.regs.get? .x11 = some n := by
                simp [a48, a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
              simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                run_read _ .x11 _ (inStage a48 _ _ _ (by decide) vReg)]
            let a50 := advance a48 .x11 (n - 4) (address l.actualEntry 50)
            have e48 : Executes [event l.actualEntry 48] a48 a50 := by
              have run := stepAdd h .remaining rfl f48 (read_put _ _ _) n addSource48
              change Executes [event l.actualEntry 48] a48
                (advance a48 .x11 (n + sign_extend (m := 64) (-4 : BitVec 12)) (address l.actualEntry 50)) at run
              rw [show sign_extend (m := 64) (-4 : BitVec 12) = (-4 : Address) by decide] at run
              have same : n + (-4 : Address) = n - 4 := (BitVec.sub_eq_add_neg n 4).symm
              rw [same] at run
              exact run
            have f50 := frame_trans f48 (frameAdvance s.footprint a48 .x11 (n - 4)
              (address l.actualEntry 50) (by simp [ScratchRegister]))
            have argA50 : (rX_bits (r 15)).run (put a50 .nextPC (address l.actualEntry 54)) =
                .ok ((x 3).setWidth 64) (put a50 .nextPC (address l.actualEntry 54)) := by
              have vReg : a50.regs.get? .x15 = some ((x 3).setWidth 64) := by
                simp [a50, a48, a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
              simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                run_read _ .x15 _ (inStage a50 _ _ _ (by decide) vReg)]
            have argB50 : (rX_bits (r 11)).run (put a50 .nextPC (address l.actualEntry 54)) =
                .ok (n - 4) (put a50 .nextPC (address l.actualEntry 54)) := by
              have vReg : a50.regs.get? .x11 = some (n - 4) := by
                simp [a50, a48, a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
              simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
                run_read _ .x11 _ (inStage a50 _ _ _ (by decide) vReg)]
            have branch50 (taken : Bool) (choice : condition .BNE (n - 4) ((x 3).setWidth 64) = taken) :=
              stepBranch h f50 (i := 50) (target := 66) (a := 15) (b := 11) (delta := 16)
                (by decide) (read_put _ _ _) rfl (by decide) (next _ 50 16)
                  ((x 3).setWidth 64) (n - 4) argA50 argB50 taken choice
            by_cases fit : n.toNat - 4 ≠ (x 3).toNat
            · let bad := setPCs a50 (address l.actualEntry 66)
              have e50 : Executes [event l.actualEntry 50] a50 bad :=
                branch50 true (by simp [byteNat, fit, subNat short] <;> omega)
              have frame := frame_trans f50 (frameSetPCs _ a50 (address l.actualEntry 66))
              obtain ⟨last, tail, ret, status, finalFrame, mem⟩ := rejectPath h frame (atSetPCs _ _)
              have path : p.route = .dataExtent := by simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt, dv, fit]
              refine ⟨last, ?_, ret, ?_, finalFrame, ?_⟩
              · rw [path]
                exact e0.append (e2.append (e4.append (e8.append (e12.append (e14.append (e18.append (e22.append (e26.append (e30.append (e34.append (e36.append (e40.append (e44.append (e48.append (e50.append (tail))))))))))))))))
              · simpa [located _ path] using status
              · simpa [specMemory, located _ path] using mem
            · let a54 := setPCs a50 (address l.actualEntry 54)
              have e50 : Executes [event l.actualEntry 50] a50 a54 :=
                branch50 false (by simp [byteNat, fit, subNat short] <;> omega)
              have f54 := frame_trans f50 (frameSetPCs _ a50 (address l.actualEntry 54))
              have outptr : a54.regs.get? .x12 = some s.output := by
                simp [a54, a50, a48, a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
              have kind : a54.regs.get? .x14 = some ((x 1).setWidth 64) := by
                simp [a54, a50, a48, a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
              have dataOffset : a54.regs.get? .x16 = some 4 := by
                simp [a54, a50, a48, a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
              have dataLength : a54.regs.get? .x15 = some ((x 3).setWidth 64) := by
                simp [a54, a50, a48, a44, a40, a36, a34, a30, a26, a22, a18, a14, a12, a8, a4, a2, advance, setPCs, put, Std.ExtDHashMap.get?_insert, h.atSpan, h.atOutput]
              obtain ⟨last, tail, ret, status, frame, mem⟩ :=
                acceptPath h f54 (atSetPCs _ _) ((x 1).setWidth 64) 4 ((x 3).setWidth 64)
                  outptr kind dataOffset dataLength
              have path : p.route = .accepted := by
                simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt, dv, fit]
              refine ⟨last, ?_, ret, ?_, frame, ?_⟩
              · rw [path]
                exact e0.append (e2.append (e4.append (e8.append (e12.append (e14.append (e18.append (e22.append (e26.append (e30.append (e34.append (e36.append (e40.append (e44.append (e48.append (e50.append (tail))))))))))))))))
              · simpa [located _ path] using status
              · simpa [specMemory, located _ path, b1, b3, wordOfByte] using mem

private theorem modelExec {l s} (h : Loaded l s) :
    ∃ t, registered.run l s (trace (key l s)) t ∧
      t.physicalAt = s.physicalAt ∧
      t.machine.regs.get? .x10 = some (key l s).required.1 ∧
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
    (match (key l s).required.2 with
      | some (tag, start, stop) => word t s.output = tag ∧
          word t (address s.output 8) = start ∧ word t (address s.output 16) = stop
      | none => before t = before s) ∧
    (∀ a, ¬ (region s.output 24).Contains a → before t a = before s a) := by
  cases value : (key l s).required.2 with
  | none =>
    have all : before t = before s := by
      funext a
      simp [before, liveByte, same, mem, specMemory, value]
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
      unfold before liveByte
      rw [same, hp, memory]
      have p16 := outsideWord (address phys j) 0 j (by omega) (by simp) 16 (by decide) (by omega)
      have p8 := outsideWord (address phys j) 0 j (by omega) (by simp) 8 (by decide) (by omega)
      rw [show c = patchWord b (address phys 16) stop from rfl, patchWord_outside _ _ _ _ p16,
        show b = patchWord a (address phys 8) start from rfl, patchWord_outside _ _ _ _ p8]
      exact congrArg (fun o => Option.getD o 0) (patchWord_byte s.machine phys tag j hj)
    · apply readWord
      intro j hj
      unfold before liveByte
      rw [same, physical 8 j (by omega), memory]
      have apart := outsideWord (address phys (8 + j)) 8 j (by omega) rfl 16 (by decide) (by omega)
      rw [show c = patchWord b (address phys 16) stop from rfl, patchWord_outside _ _ _ _ apart, ← next]
      exact congrArg (fun o => Option.getD o 0) (patchWord_byte a (address phys 8) start j hj)
    · apply readWord
      intro j hj
      unfold before liveByte
      rw [same, physical 16 j (by omega), memory, ← next]
      exact congrArg (fun o => Option.getD o 0) (patchWord_byte b (address phys 16) stop j hj)
    · intro q hq
      unfold before liveByte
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
      t.machine.regs.get? .x10 = some (key l s).required.1 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧ t.machine.mem = specMemory (key l s) s ∧
      events = trace (key l s) := by
    obtain ⟨u, chosen, same, status, frame, mem⟩ := modelExec h
    obtain ⟨⟨a, rfl, aRun, aPC⟩, aEarly⟩ := run
    obtain ⟨⟨b, rfl, bRun, bPC⟩, bEarly⟩ := chosen
    obtain ⟨rfl, rfl⟩ := Executes.unique aRun bRun aPC bPC aEarly bEarly
    exact ⟨same, status, frame, mem, rfl⟩
  have ref (l : Load .linuxRV) (s : Guest) (_ : Loaded l s) :
      results registered s = (key l s).required :=
    reference_slice (before s) s.span s.count
  apply completed registered
  · intro l s t h run
    change (t.machine.regs.get? .x10).getD 0 = _
    rw [(result h run).2.1, ref l s h]
    rfl
  · intro l s t h run
    obtain ⟨same, _, frame, mem, _⟩ := result h run
    have words := outputWords h same mem
    change (match (results registered s).2 with
      | some (k, i, n) => _
      | none => _) ∧ _ ∧ _
    rw [ref l s h]
    exact ⟨words.1, words.2, frame⟩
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
      change (trace (key l s)).length ≤ 21
      unfold trace
      rw [List.length_map]
      cases (key l s).route
      all_goals decide +kernel
  · exact ref
  · intro l s t events h run
    exact (result h run).2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    exact if_pos (traceSafe _ h.geometry e member).2.2.2

end Quic.PbKey.RISCV64
