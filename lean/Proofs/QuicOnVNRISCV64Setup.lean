import Proofs.RISCV64ResidentWord
import Proofs.QuicOnVNRISCV64Scan

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

private theorem testLow (a : Word) : a &&& 3 = 0 ↔ a.toNat % 4 = 0 := by
  rw [← BitVec.toNat_inj]
  change a.toNat &&& 3 = 0 ↔ a.toNat % 4 = 0
  rw [show (3 : Nat) = 2^2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem testFlags (a : Word) : ((a >>> (11 : Nat)) &&& 3) = 0 ↔ a &&& 6144 = 0 := by
  have e : (((a >>> (11 : Nat)) &&& 3) <<< (11 : Nat)) = a &&& 6144 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h : 11 ≤ i
    · simp [h]
      have m : (3#64).getLsbD (i-11) = (6144#64).getLsbD i := by
        rw [show (6144#64) = (3#64 <<< (11 : Nat)) by decide, BitVec.getLsbD_shiftLeft]
        simp [h, hi]
      rw [m]
      simp [hi, Nat.not_lt.mpr h]
    · have m : (6144#64).getLsbD i = false := by
        rw [show (6144#64) = (3#64 <<< (11 : Nat)) by decide, BitVec.getLsbD_shiftLeft]
        simp [h]
      simp [h, m]
  constructor
  · intro h
    rw [h] at e
    exact e.symm
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (((a >>> (11 : Nat)) &&& 3) : Word).getLsbD i = (0#64).getLsbD i
    by_cases small : i < 2
    · have eq := congrArg (fun x : Word => x.getLsbD (i+11)) (e.trans h)
      change (((a >>> (11 : Nat)) &&& 3) <<< (11 : Nat) : Word).getLsbD (i+11) = _ at eq
      simp [BitVec.getLsbD_shiftLeft, show i+11-11=i by omega] at eq
      have ha : i + 11 < 64 := by omega
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_comm] using eq ha
    · have zero : (3#64).getLsbD i = false := by
        have le : 2 ≤ i := by omega
        have lower : (4 : Nat) ≤ Nat.pow 2 i := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) le
        have sm := Nat.testBit_lt_two_pow (x := 3) (i := i) (show (3 : Nat) < Nat.pow 2 i by omega)
        simpa [BitVec.getLsbD] using sm
      simp [BitVec.getLsbD_and, zero]

def setupSchedule (k : Public) : List Observation :=
  [scanEvent k.entry 0 2 (some (k.extent,8)), scanEvent k.entry 2 2] ++
  if k.bytes.isEmpty then [] else
    [scanEvent k.entry 4 4, scanEvent k.entry 8 4] ++
    if k.bytes.length % 4 ≠ 0 then [] else
      [scanEvent k.entry 12 4 (some (atOffset k.conn 16,8)), scanEvent k.entry 16 4] ++
      if k.role ≠ 0 then [] else
        [scanEvent k.entry 20 4 (some (atOffset k.conn 8,8)), scanEvent k.entry 24 2,
         scanEvent k.entry 26 4] ++
        if k.state ≠ 1 then [] else
          [scanEvent k.entry 30 2 (some (atOffset k.conn 72,8)), scanEvent k.entry 32 4,
           scanEvent k.entry 36 4, scanEvent k.entry 40 4]

def setupPass (k : Public) : Bool :=
  properExtent k.bytes.length && (k.role == 0 && k.state == 1 && k.gates == 0)

theorem setupPass_spec (k : Public) :
    setupPass k = true ↔ k.bytes.length ≠ 0 ∧ k.bytes.length % 4 = 0 ∧
      k.role = 0 ∧ k.state = 1 ∧ k.gates = 0 := by
  simp [setupPass, properExtent, and_assoc]

theorem keyWireLength {l : Load .linuxRV} {s : State} :
    (key l s).bytes.length = (read s (key l s).extent).toNat :=
  wireLength _ _ _

theorem keyRegA0 (l : Load .linuxRV) (s : State) : (key l s).versions = G.a0.get s.cpu := by
  simpa [key, G.reg, G.width] using scanReg .a0 s.cpu

theorem keyRegA1 (l : Load .linuxRV) (s : State) : (key l s).conn = G.a1.get s.cpu := by
  simpa [key, G.reg, G.width] using scanReg .a1 s.cpu

theorem keyRegA2 (l : Load .linuxRV) (s : State) : (key l s).extent = G.a2.get s.cpu := by
  simpa [key, G.reg, G.width] using scanReg .a2 s.cpu

theorem setupKeyEntry (l : Load .linuxRV) (s : State) : (key l s).entry = l.actualEntry := rfl

def setupWord (s : State) (a : Word) : Word := read s a

theorem setupLoadValue {l : Load .linuxRV} {s : State} {i : Nat}
    (c : Cursor l s i) (ptr : Word) (h : c.cpu.mem = s.cpu.mem) :
    loadResult s c.cpu ptr false = setupWord s ptr := by
  unfold loadResult setupWord read view
  rw [h]
  rfl

theorem setupBranchOffset (base : Word) (i j : Nat) (a : BitVec 13)
    (h : BitVec.ofNat 64 i + sign_extend a = BitVec.ofNat 64 j) :
    atOffset base i + sign_extend a = atOffset base j := by
  simp only [atOffset, BitVec.add_assoc, h]

theorem setupAlign {l : Load .linuxRV} {s : State} (entry : Loaded l s)
    (i : Nat) (hi : i % 8 = 0) : (atOffset (key l s).conn i).toNat % 8 = 0 := by
  rw [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), entry.geometry.connAlign, hi]


def Cursor.entry {l : Load .linuxRV} {s : State} (h : Loaded l s) : Cursor l s 0 :=
  ⟨s.cpu, by simpa [atOffset] using h.pc, by
    intro g
    apply h.registers
    cases g <;> decide +kernel, resident_refl _ _⟩

structure Setup {l : Load .linuxRV} {s : State} (entry : Loaded l s) (passed : Bool) where
  cursor : Cursor l s (if passed then 44 else 132)
  path : Prefix (Cursor.entry entry) cursor (setupSchedule (key l s))
  versions : G.a0.get cursor.cpu = (key l s).versions
  connArg : G.a1.get cursor.cpu = (key l s).conn
  count : G.a2.get cursor.cpu = BitVec.ofNat 64 (key l s).bytes.length
  flags : passed = true →
    G.a3.get cursor.cpu = (readConnection (read s) (key l s).conn).flags
  mem : cursor.cpu.mem = s.cpu.mem
  nonreg : preserved s.cpu cursor.cpu

private theorem Cursor.setupRead {l : Load .linuxRV} {s : State} {i : Nat} (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (n : Nat) (a : BitVec 12) (b d : G) (ptr : Word)
    (scope : readScope (key l s) ptr 8) (align : ptr.toNat % 8 = 0)
    (addr : loadAddress c.cpu b a = ptr) (mem : c.cpu.mem = s.cpu.mem)
    (decoded : expandedAt i = some (n, .LOAD (a, .Regidx b.index, .Regidx d.index, false, 8))) :
    Prefix c (c.writeStage n d (setupWord s ptr)) [observe c.cpu (atOffset l.actualEntry i) i n] := by
  have h := Cursor.load c entry hi n a b d false (by simpa [addr] using scope)
    (by simpa [addr] using align) decoded
  rw [addr, setupLoadValue c ptr mem] at h
  exact h

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 6000000 in
theorem setup {l : Load .linuxRV} {s : State} (entry : Loaded l s) :
    Nonempty (Setup entry (setupPass (key l s))) := by
  let k := key l s
  change Nonempty (Setup entry (setupPass k))
  let c0 := Cursor.entry entry
  have extRole : setupWord s (atOffset k.conn 16) = k.role := rfl
  have extState : setupWord s (atOffset k.conn 8) = k.state := rfl
  have extFlags : setupWord s (atOffset k.conn 72) &&& 6144 = k.gates := rfl
  have countWord : setupWord s k.extent = BitVec.ofNat 64 k.bytes.length := by
    rw [keyWireLength]
    exact BitVec.toNat_inj.mp (by simp [setupWord, k])
  have arg0 : G.a0.get c0.cpu = k.versions := (keyRegA0 l s).symm
  have arg1 : G.a1.get c0.cpu = k.conn := (keyRegA1 l s).symm
  have arg2 : G.a2.get c0.cpu = k.extent := (keyRegA2 l s).symm
  have nr : preserved s.cpu c0.cpu := rfl
  have base : k.entry = l.actualEntry := rfl
  have regConn (m : RAMMachine) : reg m .x11 = G.a1.get m := by
    simpa [G.reg, G.width] using scanReg .a1 m
  have regExtent (m : RAMMachine) : reg m .x12 = G.a2.get m := by
    simpa [G.reg, G.width] using scanReg .a2 m
  have p0 : loadAddress c0.cpu .a2 0 = k.extent := by
    unfold loadAddress
    rw [show sign_extend (m := 64) (0 : BitVec 12) = (0 : Word) from rfl]
    simp [c0, arg2, atOffset]
  let c2 : Cursor l s 2 := c0.writeStage 2 .a2 (setupWord s (k.extent))
  have h0 : Prefix c0 c2 [scanEvent l.actualEntry 0 2 (some (k.extent,8))] := by
    have h := Cursor.setupRead c0 entry (by decide +kernel) 2 0 .a2 .a2 (k.extent)
      (Or.inl ⟨rfl, Or.inl rfl⟩) (entry.geometry.extentAlign) p0 rfl rfl
    simpa [observe, scanEvent, c0, regConn, regExtent, arg1, arg2, roleOffset, stateOffset,
      flagsOffset] using h
  have test2 : (srcValue c2.cpu (some .a2) = srcValue c2.cpu none) ↔ (k.bytes.isEmpty = true) := by
    have val : (srcValue c2.cpu (some .a2) = srcValue c2.cpu none) ↔ (setupWord s k.extent = 0) := by
      simp [c0, c2, srcValue, Imm.value, extRole, extState] <;> rfl
    rw [val]
    have eq : BitVec.ofNat 64 k.bytes.length = 0 ↔ k.bytes.length = 0 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      · rfl
      · rw [keyWireLength]
        exact BitVec.isLt _
    rw [countWord, eq]
    simp
  by_cases g2 : k.bytes.isEmpty = true
  · let stop : Cursor l s 132 := c2.branchStage 2 132 true
    have h2 : Prefix c2 stop [scanEvent l.actualEntry 2 2] := by
      apply Cursor.branch c2 entry (by decide +kernel) 2 132 (by decide +kernel) false true 130
        (some .a2) none (branchOffset _ 2 132 130 rfl) _ rfl
      have near := test2.2 g2
      simpa using near
    have pass : setupPass k = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact (setupPass_spec _ |>.mp h).1 (List.length_eq_zero_iff.mpr (by simpa using g2))
    have allSteps := h0.trans (h2)
    have ph : Prefix c0 stop (setupSchedule k) := by
      simpa [setupSchedule, base, g2] using allSteps
    rw [pass]
    refine ⟨⟨stop, ph, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [stop, c0, c2, arg0] <;> rfl
    · simp [stop, c0, c2, arg1] <;> rfl
    · simp [stop, c0, c2, countWord] <;> rfl
    · intro contra
      cases contra
    · rfl
    · rfl
  · let c4 : Cursor l s 4 := c2.branchStage 2 132 false
    have h2 : Prefix c2 c4 [scanEvent l.actualEntry 2 2] := by
      apply Cursor.branch c2 entry (by decide +kernel) 2 132 (by decide +kernel) false false 130
        (some .a2) none (branchOffset _ 2 132 130 rfl) _ rfl
      have near := (not_congr test2).2 g2
      simpa using near
    let v4 := Imm.and.value (srcValue c4.cpu (some .a2)) (sign_extend (m := 64) (3 : BitVec 12))
    let c8 : Cursor l s 8 := c4.writeStage 4 .t0 v4
    have h4 : Prefix c4 c8 [scanEvent l.actualEntry 4 4] :=
      Cursor.imm c4 entry (by decide +kernel) 4 .and 3 (some .a2) .t0 rfl
    have test8 : (srcValue c8.cpu (some .t0) = srcValue c8.cpu none) ↔ (¬ (k.bytes.length % 4 ≠ 0)) := by
      have val : (srcValue c8.cpu (some .t0) = srcValue c8.cpu none) ↔ (setupWord s k.extent &&& 3 = 0) := by
        simp [c0, c2, c4, c8, v4, srcValue, Imm.value, extRole, extState] <;> rfl
      rw [val]
      change (read s (key l s).extent &&& 3 = 0) ↔ _
      rw [testLow, ← keyWireLength (l := l) (s := s)]
      simp [k]
    by_cases g8 : k.bytes.length % 4 ≠ 0
    · let stop : Cursor l s 132 := c8.branchStage 4 132 true
      have h8 : Prefix c8 stop [scanEvent l.actualEntry 8 4] := by
        apply Cursor.branch c8 entry (by decide +kernel) 4 132 (by decide +kernel) true true 124
          (some .t0) none (branchOffset _ 8 132 124 rfl) _ rfl
        have near := (not_congr test8).2 (by simpa using g8)
        simpa using near
      have pass : setupPass k = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact g8 (setupPass_spec _ |>.mp h).2.1
      have allSteps := h0.trans (h2.trans (h4.trans (h8)))
      have ph : Prefix c0 stop (setupSchedule k) := by
        simpa [setupSchedule, base, g2, g8] using allSteps
      rw [pass]
      refine ⟨⟨stop, ph, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [stop, c0, c2, c4, c8, arg0] <;> rfl
      · simp [stop, c0, c2, c4, c8, arg1] <;> rfl
      · simp [stop, c0, c2, c4, c8, countWord] <;> rfl
      · intro contra
        cases contra
      · rfl
      · rfl
    · let c12 : Cursor l s 12 := c8.branchStage 4 132 false
      have h8 : Prefix c8 c12 [scanEvent l.actualEntry 8 4] := by
        apply Cursor.branch c8 entry (by decide +kernel) 4 132 (by decide +kernel) true false 124
          (some .t0) none (branchOffset _ 8 132 124 rfl) _ rfl
        have near := test8.2 g8
        simpa using near
      have p12 : loadAddress c12.cpu .a1 16 = atOffset k.conn 16 := by
        unfold loadAddress
        rw [show sign_extend (m := 64) (16 : BitVec 12) = (16 : Word) from rfl]
        simp [c0, c2, c4, c8, c12, arg1, atOffset]
      let c16 : Cursor l s 16 := c12.writeStage 4 .t0 (setupWord s (atOffset k.conn 16))
      have h12 : Prefix c12 c16 [scanEvent l.actualEntry 12 4 (some (atOffset k.conn 16,8))] := by
        have h := Cursor.setupRead c12 entry (by decide +kernel) 4 16 .a1 .t0 (atOffset k.conn 16)
          (Or.inl ⟨rfl, Or.inr ⟨16, by decide +kernel, rfl⟩⟩) (setupAlign entry 16 (by decide +kernel)) p12 rfl rfl
        simpa [observe, scanEvent, c0, c2, c4, c8, c12, regConn, regExtent, arg1, arg2, roleOffset, stateOffset,
          flagsOffset] using h
      have test16 : (srcValue c16.cpu (some .t0) = srcValue c16.cpu none) ↔ (¬ (k.role ≠ 0)) := by
        have val : (srcValue c16.cpu (some .t0) = srcValue c16.cpu none) ↔ (k.role = 0) := by
          simp [c0, c2, c4, c8, c12, c16, v4, srcValue, Imm.value, extRole, extState] <;> rfl
        rw [val]
        simp [extRole, extState, extFlags, testFlags]
      by_cases g16 : k.role ≠ 0
      · let stop : Cursor l s 132 := c16.branchStage 4 132 true
        have h16 : Prefix c16 stop [scanEvent l.actualEntry 16 4] := by
          apply Cursor.branch c16 entry (by decide +kernel) 4 132 (by decide +kernel) true true 116
            (some .t0) none (branchOffset _ 16 132 116 rfl) _ rfl
          have near := (not_congr test16).2 (by simpa using g16)
          simpa using near
        have pass : setupPass k = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          exact g16 (setupPass_spec _ |>.mp h).2.2.1
        have allSteps := h0.trans (h2.trans (h4.trans (h8.trans (h12.trans (h16)))))
        have ph : Prefix c0 stop (setupSchedule k) := by
          simpa [setupSchedule, base, g2, g8, show ¬ k.role = 0#64 from g16] using allSteps
        rw [pass]
        refine ⟨⟨stop, ph, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · simp [stop, c0, c2, c4, c8, c12, c16, arg0] <;> rfl
        · simp [stop, c0, c2, c4, c8, c12, c16, arg1] <;> rfl
        · simp [stop, c0, c2, c4, c8, c12, c16, countWord] <;> rfl
        · intro contra
          cases contra
        · rfl
        · rfl
      · let c20 : Cursor l s 20 := c16.branchStage 4 132 false
        have h16 : Prefix c16 c20 [scanEvent l.actualEntry 16 4] := by
          apply Cursor.branch c16 entry (by decide +kernel) 4 132 (by decide +kernel) true false 116
            (some .t0) none (branchOffset _ 16 132 116 rfl) _ rfl
          have near := test16.2 g16
          simpa using near
        have p20 : loadAddress c20.cpu .a1 8 = atOffset k.conn 8 := by
          unfold loadAddress
          rw [show sign_extend (m := 64) (8 : BitVec 12) = (8 : Word) from rfl]
          simp [c0, c2, c4, c8, c12, c16, c20, arg1, atOffset]
        let c24 : Cursor l s 24 := c20.writeStage 4 .t0 (setupWord s (atOffset k.conn 8))
        have h20 : Prefix c20 c24 [scanEvent l.actualEntry 20 4 (some (atOffset k.conn 8,8))] := by
          have h := Cursor.setupRead c20 entry (by decide +kernel) 4 8 .a1 .t0 (atOffset k.conn 8)
            (Or.inl ⟨rfl, Or.inr ⟨8, by decide +kernel, rfl⟩⟩) (setupAlign entry 8 (by decide +kernel)) p20 rfl rfl
          simpa [observe, scanEvent, c0, c2, c4, c8, c12, c16, c20, regConn, regExtent, arg1, arg2, roleOffset, stateOffset,
            flagsOffset] using h
        let v24 := Imm.add.value (srcValue c24.cpu none) (sign_extend (m := 64) (1 : BitVec 12))
        let c26 : Cursor l s 26 := c24.writeStage 2 .t1 v24
        have h24 : Prefix c24 c26 [scanEvent l.actualEntry 24 2] :=
          Cursor.imm c24 entry (by decide +kernel) 2 .add 1 none .t1 rfl
        have test26 : (srcValue c26.cpu (some .t0) = srcValue c26.cpu (some .t1)) ↔ (¬ (k.state ≠ 1)) := by
          have val : (srcValue c26.cpu (some .t0) = srcValue c26.cpu (some .t1)) ↔ (k.state = 1) := by
            simp [c0, c2, c4, c8, c12, c16, c20, c24, c26, v4, v24, srcValue, Imm.value, extRole, extState] <;> rfl
          rw [val]
          simp [extRole, extState, extFlags, testFlags]
        by_cases g26 : k.state ≠ 1
        · let stop : Cursor l s 132 := c26.branchStage 4 132 true
          have h26 : Prefix c26 stop [scanEvent l.actualEntry 26 4] := by
            apply Cursor.branch c26 entry (by decide +kernel) 4 132 (by decide +kernel) true true 106
              (some .t0) (some .t1) (branchOffset _ 26 132 106 rfl) _ rfl
            have near := (not_congr test26).2 (by simpa using g26)
            simpa using near
          have pass : setupPass k = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            exact g26 (setupPass_spec _ |>.mp h).2.2.2.1
          have allSteps := h0.trans (h2.trans (h4.trans (h8.trans (h12.trans (h16.trans (h20.trans (h24.trans (h26))))))))
          have ph : Prefix c0 stop (setupSchedule k) := by
            simpa [setupSchedule, base, g2, g8, show k.role = 0#64 by simpa using g16,
              show ¬ k.state = 1#64 from g26] using allSteps
          rw [pass]
          refine ⟨⟨stop, ph, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
          · simp [stop, c0, c2, c4, c8, c12, c16, c20, c24, c26, arg0] <;> rfl
          · simp [stop, c0, c2, c4, c8, c12, c16, c20, c24, c26, arg1] <;> rfl
          · simp [stop, c0, c2, c4, c8, c12, c16, c20, c24, c26, countWord] <;> rfl
          · intro contra
            cases contra
          · rfl
          · rfl
        · let c30 : Cursor l s 30 := c26.branchStage 4 132 false
          have h26 : Prefix c26 c30 [scanEvent l.actualEntry 26 4] := by
            apply Cursor.branch c26 entry (by decide +kernel) 4 132 (by decide +kernel) true false 106
              (some .t0) (some .t1) (branchOffset _ 26 132 106 rfl) _ rfl
            have near := test26.2 g26
            simpa using near
          have p30 : loadAddress c30.cpu .a1 72 = atOffset k.conn 72 := by
            unfold loadAddress
            rw [show sign_extend (m := 64) (72 : BitVec 12) = (72 : Word) from rfl]
            simp [c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, arg1, atOffset]
          let c32 : Cursor l s 32 := c30.writeStage 2 .a3 (setupWord s (atOffset k.conn 72))
          have h30 : Prefix c30 c32 [scanEvent l.actualEntry 30 2 (some (atOffset k.conn 72,8))] := by
            have h := Cursor.setupRead c30 entry (by decide +kernel) 2 72 .a1 .a3 (atOffset k.conn 72)
              (Or.inl ⟨rfl, Or.inr ⟨72, by decide +kernel, rfl⟩⟩) (setupAlign entry 72 (by decide +kernel)) p30 rfl rfl
            simpa [observe, scanEvent, c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, regConn, regExtent, arg1, arg2, roleOffset, stateOffset,
              flagsOffset] using h
          let v32 := G.a3.get c32.cpu >>> (11 : Nat)
          let c36 : Cursor l s 36 := c32.writeStage 4 .t0 v32
          have h32 : Prefix c32 c36 [scanEvent l.actualEntry 32 4] :=
            Cursor.shift c32 entry (by decide +kernel) 4 .a3 .t0 rfl
          let v36 := Imm.and.value (srcValue c36.cpu (some .t0)) (sign_extend (m := 64) (3 : BitVec 12))
          let c40 : Cursor l s 40 := c36.writeStage 4 .t0 v36
          have h36 : Prefix c36 c40 [scanEvent l.actualEntry 36 4] :=
            Cursor.imm c36 entry (by decide +kernel) 4 .and 3 (some .t0) .t0 rfl
          have test40 : (srcValue c40.cpu (some .t0) = srcValue c40.cpu none) ↔ (¬ (k.gates ≠ 0)) := by
            have val : (srcValue c40.cpu (some .t0) = srcValue c40.cpu none) ↔ (((setupWord s (atOffset k.conn 72) >>> (11 : Nat)) &&& 3) = 0) := by
              simp [c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, v4, v24, v32, v36, srcValue, Imm.value, extRole, extState] <;> rfl
            rw [val]
            rw [testFlags, extFlags]
            simp
          by_cases g40 : k.gates ≠ 0
          · let stop : Cursor l s 132 := c40.branchStage 4 132 true
            have h40 : Prefix c40 stop [scanEvent l.actualEntry 40 4] := by
              apply Cursor.branch c40 entry (by decide +kernel) 4 132 (by decide +kernel) true true 92
                (some .t0) none (branchOffset _ 40 132 92 rfl) _ rfl
              have near := (not_congr test40).2 (by simpa using g40)
              simpa using near
            have pass : setupPass k = false := by
              apply Bool.eq_false_iff.mpr
              intro h
              exact g40 ((setupPass_spec _).mp h).2.2.2.2
            have allSteps := h0.trans (h2.trans (h4.trans (h8.trans (h12.trans (h16.trans (h20.trans (h24.trans (h26.trans (h30.trans (h32.trans (h36.trans (h40))))))))))))
            have ph : Prefix c0 stop (setupSchedule k) := by
              simpa [setupSchedule, base, g2, g8, show k.role = 0#64 by simpa using g16,
                show k.state = 1#64 by simpa using g26] using allSteps
            rw [pass]
            refine ⟨⟨stop, ph, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
            · simp [stop, c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, arg0] <;> rfl
            · simp [stop, c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, arg1] <;> rfl
            · simp [stop, c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, countWord] <;> rfl
            · intro contra
              cases contra
            · rfl
            · rfl
          · let c44 : Cursor l s 44 := c40.branchStage 4 132 false
            have h40 : Prefix c40 c44 [scanEvent l.actualEntry 40 4] := by
              apply Cursor.branch c40 entry (by decide +kernel) 4 132 (by decide +kernel) true false 92
                (some .t0) none (branchOffset _ 40 132 92 rfl) _ rfl
              have near := test40.2 g40
              simpa using near
            have pass : setupPass k = true := by
              apply setupPass_spec _ |>.mpr
              refine ⟨?_, by simpa using g8, by simpa using g16, by simpa using g26, by simpa using g40⟩
              intro hz
              exact g2 (by simp [List.length_eq_zero_iff.mp hz])
            have allSteps := h0.trans (h2.trans (h4.trans (h8.trans (h12.trans (h16.trans (h20.trans (h24.trans (h26.trans (h30.trans (h32.trans (h36.trans (h40))))))))))))
            have ph : Prefix c0 c44 (setupSchedule k) := by
              simpa [setupSchedule, base, g2, g8, show k.role = 0#64 by simpa using g16,
                show k.state = 1#64 by simpa using g26] using allSteps
            rw [pass]
            refine ⟨⟨c44, ph, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
            · simp [c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, c44, arg0] <;> rfl
            · simp [c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, c44, arg1] <;> rfl
            · simp [c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, c44, countWord] <;> rfl
            · intro _
              simp [c0, c2, c4, c8, c12, c16, c20, c24, c26, c30, c32, c36, c40, c44, setupWord] <;> rfl
            · rfl
            · rfl

end Quic.OnVN.RISCV64
