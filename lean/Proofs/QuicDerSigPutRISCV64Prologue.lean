import Proofs.QuicDerSigPutRISCV64RAM

set_option maxRecDepth 2000
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address address_zero event writeAt sites callReturn)
open Quic.DerIntPut.RISCV64 (Guest r reg view liveByte advance wordStore inStage)

theorem afterAdvance {t : RAMMachine} {q : Register} (v : RegisterType q) (pc : Address)
    (f : q ≠ .PC) : (advance t q v pc).regs.get? q = some v := by
  exact (read_put_other _ _ _ _ f).trans (read_put _ _ _)

theorem afterAdvanceKeep {t : RAMMachine} {q dest : Register} (v : RegisterType dest) (pc : Address)
    (h1 : q ≠ .PC) (h2 : q ≠ .nextPC) (h3 : q ≠ dest) :
    (advance t dest v pc).regs.get? q = t.regs.get? q := by
  unfold advance
  rw [read_put_other _ _ _ _ h1, read_put_other _ _ _ _ h3, read_put_other _ _ _ _ h2]

theorem afterWordStore {g : Guest} {t : RAMMachine} {q : Register} (a v pc : Address)
    (h1 : q ≠ .PC) (h2 : q ≠ .nextPC) :
    (wordStore g t a v pc).regs.get? q = t.regs.get? q := by
  unfold wordStore
  rw [read_put_other _ _ _ _ h1]
  exact read_put_other _ _ _ _ h2

def startTrace (b f : Address) : List Access :=
  [event b 0, writeAt b 2 (address f 40) 8, writeAt b 4 (address f 0) 8,
    writeAt b 6 (address f 8) 8, writeAt b 8 (address f 16) 8] ++ sites b [10,12,14]

structure NestedReady (base : Address) (p : Public) (g : Guest) (t : RAMMachine) (second : Bool) : Prop where
  active : Active g t
  pc : t.regs.get? .PC = some (base - 96)
  link : t.regs.get? .x1 = some (address base (if second then 38 else 18))
  sp : t.regs.get? .x2 = some (p.stackBase .linuxRV)
  src : t.regs.get? .x10 = some (address p.src (if second then 32 else 0))
  dst : t.regs.get? .x11 = some (address p.dst (2 + if second then p.r.bytes else 0))
  written : t.regs.get? .x12 = some (address (p.stackBase .linuxRV) (if second then 32 else 24))
  scratch : ∀ q ∈ [.x13,.x14,.x15,.x16], (t.regs.get? q).isSome

structure SavedWords (p : Public) (g : Guest) (t : RAMMachine) : Prop where
  first : mappedBytes (view g t) (address (p.stackBase .linuxRV) 0) 8 = p.src
  dst : mappedBytes (view g t) (address (p.stackBase .linuxRV) 8) 8 = p.dst
  written : mappedBytes (view g t) (address (p.stackBase .linuxRV) 16) 8 = p.written
  returnWord : mappedBytes (view g t) (address (p.stackBase .linuxRV) 40) 8 = p.returnPC

theorem prologue {l g} (entry : Loaded l g) :
    let p := key l g
    ∃ t : RAMMachine,
      Executes (startTrace l.actualEntry (p.stackBase .linuxRV)) g.machine t ∧
      NestedReady l.actualEntry p g t false ∧ SavedWords p g t ∧
      ByteFrame g (p.stackWritable .linuxRV).Contains g.machine t := by
  dsimp only
  let p := key l g
  let b := l.actualEntry
  let f := p.stackBase .linuxRV
  let s0 := g.machine
  have p0 : s0.regs.get? .PC = some (address b 0) := by rw [address_zero]; exact entry.pc
  have f0 := activeStart entry
  have x0_1 : s0.regs.get? .x1 = some p.returnPC := entry.link
  have x0_2 : s0.regs.get? .x2 = some p.sp := activeReg .x2 (entry.registers .x2 (by simp))
  have x0_10 : s0.regs.get? .x10 = some p.src := activeReg .x10 (entry.registers .x10 (by simp))
  have x0_11 : s0.regs.get? .x11 = some p.dst := activeReg .x11 (entry.registers .x11 (by simp))
  have x0_12 : s0.regs.get? .x12 = some p.written := activeReg .x12 (entry.registers .x12 (by simp))
  let s1 := advance s0 .x2 f (address b 2)
  have f1 := f0.advance .x2 f (address b 2) (by simp [ScratchRegister])
  have e1 : Executes [event b 0] s0 s1 := by
    have rd (next : Address) : (rX_bits (r 2)).run (put s0 .nextPC next) =
        .ok p.sp (put s0 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x0_2)]
    have st := stepAdd entry f0.frame (by decide : 0 ∈ offsetsRISCV64) rfl p0
      p.sp (q := .x2) rfl (by decide) rd (by intros; rfl)
    have neg : p.sp + sign_extend (m := 64) (-48#12) = f := by
      change p.sp + (-48#64) = p.sp - 48#64
      bv_omega
    change Executes [event b 0] s0 (advance s0 .x2 (p.sp + sign_extend (m := 64) (-48#12)) (address b 2)) at st
    rw [neg] at st
    exact st
  have p1 : s1.regs.get? .PC = some (address b 2) := read_put _ _ _
  have x1_1 : s1.regs.get? .x1 = some p.returnPC := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x0_1
  have x1_2 : s1.regs.get? .x2 = some f := afterAdvance _ _ (by decide)
  have x1_10 : s1.regs.get? .x10 = some p.src := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x0_10
  have x1_11 : s1.regs.get? .x11 = some p.dst := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x0_11
  have x1_12 : s1.regs.get? .x12 = some p.written := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x0_12
  let s2 := wordStore g s1 (address f 40) p.returnPC (address b 4)
  have f2 : Active g s2 := f1.stackWrite entry 5 (by decide) p.returnPC (address b 4)
  have e2 : Executes [writeAt b 2 (address f 40) 8] s1 s2 := by
    have rp : (rX_bits (r 2)).run s1 = .ok f s1 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ x1_2]
    have rp' (next : Address) : (rX_bits (r 2)).run (put s1 .nextPC next) =
        .ok f (put s1 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x1_2)]
    have rv (next : Address) : (rX_bits (r 1)).run (put s1 .nextPC next) =
        .ok p.returnPC (put s1 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x1 _ (inStage _ _ _ _ (by decide) x1_1)]
    exact stepStoreWord entry f1.frame (by decide : 2 ∈ offsetsRISCV64) rfl p1
      f p.returnPC (address f 40) rfl rp rp' rv (fun u fr => entry.stackWrite u fr 5 (by decide))
      (stackWordAligned entry 5 (by decide)) f1.x1 f1.x2
  have p2 : s2.regs.get? .PC = some (address b 4) := read_put _ _ _
  have x2_1 : s2.regs.get? .x1 = some p.returnPC := (afterWordStore _ _ _ (by decide) (by decide)).trans x1_1
  have x2_2 : s2.regs.get? .x2 = some f := (afterWordStore _ _ _ (by decide) (by decide)).trans x1_2
  have x2_10 : s2.regs.get? .x10 = some p.src := (afterWordStore _ _ _ (by decide) (by decide)).trans x1_10
  have x2_11 : s2.regs.get? .x11 = some p.dst := (afterWordStore _ _ _ (by decide) (by decide)).trans x1_11
  have x2_12 : s2.regs.get? .x12 = some p.written := (afterWordStore _ _ _ (by decide) (by decide)).trans x1_12
  let s3 := wordStore g s2 (address f 0) p.src (address b 6)
  have f3 : Active g s3 := f2.stackWrite entry 0 (by decide) p.src (address b 6)
  have e3 : Executes [writeAt b 4 (address f 0) 8] s2 s3 := by
    have rp : (rX_bits (r 2)).run s2 = .ok f s2 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ x2_2]
    have rp' (next : Address) : (rX_bits (r 2)).run (put s2 .nextPC next) =
        .ok f (put s2 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x2_2)]
    have rv (next : Address) : (rX_bits (r 10)).run (put s2 .nextPC next) =
        .ok p.src (put s2 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x10 _ (inStage _ _ _ _ (by decide) x2_10)]
    exact stepStoreWord entry f2.frame (by decide : 4 ∈ offsetsRISCV64) rfl p2
      f p.src (address f 0) rfl rp rp' rv (fun u fr => entry.stackWrite u fr 0 (by decide))
      (stackWordAligned entry 0 (by decide)) f2.x1 f2.x2
  have p3 : s3.regs.get? .PC = some (address b 6) := read_put _ _ _
  have x3_1 : s3.regs.get? .x1 = some p.returnPC := (afterWordStore _ _ _ (by decide) (by decide)).trans x2_1
  have x3_2 : s3.regs.get? .x2 = some f := (afterWordStore _ _ _ (by decide) (by decide)).trans x2_2
  have x3_10 : s3.regs.get? .x10 = some p.src := (afterWordStore _ _ _ (by decide) (by decide)).trans x2_10
  have x3_11 : s3.regs.get? .x11 = some p.dst := (afterWordStore _ _ _ (by decide) (by decide)).trans x2_11
  have x3_12 : s3.regs.get? .x12 = some p.written := (afterWordStore _ _ _ (by decide) (by decide)).trans x2_12
  let s4 := wordStore g s3 (address f 8) p.dst (address b 8)
  have f4 : Active g s4 := f3.stackWrite entry 1 (by decide) p.dst (address b 8)
  have e4 : Executes [writeAt b 6 (address f 8) 8] s3 s4 := by
    have rp : (rX_bits (r 2)).run s3 = .ok f s3 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ x3_2]
    have rp' (next : Address) : (rX_bits (r 2)).run (put s3 .nextPC next) =
        .ok f (put s3 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x3_2)]
    have rv (next : Address) : (rX_bits (r 11)).run (put s3 .nextPC next) =
        .ok p.dst (put s3 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ (inStage _ _ _ _ (by decide) x3_11)]
    exact stepStoreWord entry f3.frame (by decide : 6 ∈ offsetsRISCV64) rfl p3
      f p.dst (address f 8) rfl rp rp' rv (fun u fr => entry.stackWrite u fr 1 (by decide))
      (stackWordAligned entry 1 (by decide)) f3.x1 f3.x2
  have p4 : s4.regs.get? .PC = some (address b 8) := read_put _ _ _
  have x4_1 : s4.regs.get? .x1 = some p.returnPC := (afterWordStore _ _ _ (by decide) (by decide)).trans x3_1
  have x4_2 : s4.regs.get? .x2 = some f := (afterWordStore _ _ _ (by decide) (by decide)).trans x3_2
  have x4_10 : s4.regs.get? .x10 = some p.src := (afterWordStore _ _ _ (by decide) (by decide)).trans x3_10
  have x4_11 : s4.regs.get? .x11 = some p.dst := (afterWordStore _ _ _ (by decide) (by decide)).trans x3_11
  have x4_12 : s4.regs.get? .x12 = some p.written := (afterWordStore _ _ _ (by decide) (by decide)).trans x3_12
  let s5 := wordStore g s4 (address f 16) p.written (address b 10)
  have f5 : Active g s5 := f4.stackWrite entry 2 (by decide) p.written (address b 10)
  have e5 : Executes [writeAt b 8 (address f 16) 8] s4 s5 := by
    have rp : (rX_bits (r 2)).run s4 = .ok f s4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ x4_2]
    have rp' (next : Address) : (rX_bits (r 2)).run (put s4 .nextPC next) =
        .ok f (put s4 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x4_2)]
    have rv (next : Address) : (rX_bits (r 12)).run (put s4 .nextPC next) =
        .ok p.written (put s4 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x12 _ (inStage _ _ _ _ (by decide) x4_12)]
    exact stepStoreWord entry f4.frame (by decide : 8 ∈ offsetsRISCV64) rfl p4
      f p.written (address f 16) rfl rp rp' rv (fun u fr => entry.stackWrite u fr 2 (by decide))
      (stackWordAligned entry 2 (by decide)) f4.x1 f4.x2
  have p5 : s5.regs.get? .PC = some (address b 10) := read_put _ _ _
  have x5_1 : s5.regs.get? .x1 = some p.returnPC := (afterWordStore _ _ _ (by decide) (by decide)).trans x4_1
  have x5_2 : s5.regs.get? .x2 = some f := (afterWordStore _ _ _ (by decide) (by decide)).trans x4_2
  have x5_10 : s5.regs.get? .x10 = some p.src := (afterWordStore _ _ _ (by decide) (by decide)).trans x4_10
  have x5_11 : s5.regs.get? .x11 = some p.dst := (afterWordStore _ _ _ (by decide) (by decide)).trans x4_11
  have x5_12 : s5.regs.get? .x12 = some p.written := (afterWordStore _ _ _ (by decide) (by decide)).trans x4_12
  let s6 := advance s5 .x11 (address p.dst 2) (address b 12)
  have f6 := f5.advance .x11 (address p.dst 2) (address b 12) (by simp [ScratchRegister])
  have e6 : Executes [event b 10] s5 s6 := by
    have rd (next : Address) : (rX_bits (r 11)).run (put s5 .nextPC next) =
        .ok p.dst (put s5 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ (inStage _ _ _ _ (by decide) x5_11)]
    have st := stepAdd entry f5.frame (by decide : 10 ∈ offsetsRISCV64) rfl p5
      p.dst (q := .x11) rfl (by decide) rd (by intros; rfl)
    exact st
  have p6 : s6.regs.get? .PC = some (address b 12) := read_put _ _ _
  have x6_1 : s6.regs.get? .x1 = some p.returnPC := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x5_1
  have x6_2 : s6.regs.get? .x2 = some f := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x5_2
  have x6_10 : s6.regs.get? .x10 = some p.src := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x5_10
  have x6_11 : s6.regs.get? .x11 = some (address p.dst 2) := afterAdvance _ _ (by decide)
  have x6_12 : s6.regs.get? .x12 = some p.written := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x5_12
  let s7 := advance s6 .x12 (address f 24) (address b 14)
  have f7 := f6.advance .x12 (address f 24) (address b 14) (by simp [ScratchRegister])
  have e7 : Executes [event b 12] s6 s7 := by
    have rd (next : Address) : (rX_bits (r 2)).run (put s6 .nextPC next) =
        .ok f (put s6 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x6_2)]
    have st := stepAdd entry f6.frame (by decide : 12 ∈ offsetsRISCV64) rfl p6
      f (q := .x12) rfl (by decide) rd (by intros; rfl)
    exact st
  have p7 : s7.regs.get? .PC = some (address b 14) := read_put _ _ _
  have x7_1 : s7.regs.get? .x1 = some p.returnPC := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_1
  have x7_2 : s7.regs.get? .x2 = some f := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_2
  have x7_10 : s7.regs.get? .x10 = some p.src := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_10
  have x7_11 : s7.regs.get? .x11 = some (address p.dst 2) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_11
  have x7_12 : s7.regs.get? .x12 = some (address f 24) := afterAdvance _ _ (by decide)
  let t := put (put (put s7 .nextPC (nestedEntry l)) .x1 (address b 18)) .PC (nestedEntry l)
  have target : address b 14 + sign_extend (m := 64) (-110#21) = nestedEntry l := by
    change b + 14#64 + (-110#64) = b - 96#64
    bv_omega
  have align : Sail.BitVec.access (nestedEntry l) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    change (b - 96#64).toNat % 2 = 0
    have atBase : b.toNat % 4 = 0 := entry.entryAligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e8 := stepCall entry f7.frame (by decide : 14 ∈ offsetsRISCV64) rfl p7 target align
  have ft : Active g t := ((f7.update .nextPC (nestedEntry l) (by simp [ScratchRegister])).update
    .x1 (address b 18) (.inr (.inl rfl))).update .PC (nestedEntry l) (by simp [ScratchRegister])
  have kt {q : Register} (h1 : q ≠ .PC) (h2 : q ≠ .nextPC) (h3 : q ≠ .x1) :
      t.regs.get? q = s7.regs.get? q := by
    unfold t
    rw [read_put_other _ _ _ _ h1, read_put_other _ _ _ _ h3, read_put_other _ _ _ _ h2]
  refine ⟨t, (e1.append (e2.append (e3.append (e4.append (e5.append (e6.append (e7.append e8))))))), ?_, ?_, ?_⟩
  · refine ⟨ft, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)).trans (read_put _ _ _)
    · exact (kt (by decide) (by decide) (by decide)).trans x7_2
    · change t.regs.get? .x10 = some (address p.src 0)
      rw [address_zero]; exact (kt (by decide) (by decide) (by decide)).trans x7_10
    · exact (kt (by decide) (by decide) (by decide)).trans x7_11
    · exact (kt (by decide) (by decide) (by decide)).trans x7_12
    · intro q h
      have h1 : q ≠ .PC := by intro e; subst q; simp at h
      have h2 : q ≠ .nextPC := by intro e; subst q; simp at h
      have h3 : q ≠ .x1 := by intro e; subst q; simp at h
      have h4 : q ≠ .x2 := by intro e; subst q; simp at h
      have h5 : q ≠ .x11 := by intro e; subst q; simp at h
      have h6 : q ≠ .x12 := by intro e; subst q; simp at h
      rw [kt h1 h2 h3, afterAdvanceKeep _ _ h1 h2 h6, afterAdvanceKeep _ _ h1 h2 h5,
        afterWordStore _ _ _ h1 h2, afterWordStore _ _ _ h1 h2,
        afterWordStore _ _ _ h1 h2, afterWordStore _ _ _ h1 h2, afterAdvanceKeep _ _ h1 h2 h4]
      exact entry.registers q (by simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change mappedBytes (view g s5) (address f 0) 8 = p.src
      rw [show mappedBytes (view g s5) (address f 0) 8 = mappedBytes (view g s4) (address f 0) 8 from
        stackKeepsWord entry s4 2 0 (by decide) (by decide) (by decide) p.written]
      rw [show mappedBytes (view g s4) (address f 0) 8 = mappedBytes (view g s3) (address f 0) 8 from
        stackKeepsWord entry s3 1 0 (by decide) (by decide) (by decide) p.dst]
      exact wordReadBack g s2 _ p.src (entry.physicalWord _ (.inr ⟨0, by decide, rfl⟩))
    · change mappedBytes (view g s5) (address f 8) 8 = p.dst
      rw [show mappedBytes (view g s5) (address f 8) 8 = mappedBytes (view g s4) (address f 8) 8 from
        stackKeepsWord entry s4 2 1 (by decide) (by decide) (by decide) p.written]
      exact wordReadBack g s3 _ p.dst (entry.physicalWord _ (.inr ⟨1, by decide, rfl⟩))
    · change mappedBytes (view g s5) (address f 16) 8 = p.written
      exact wordReadBack g s4 _ p.written (entry.physicalWord _ (.inr ⟨2, by decide, rfl⟩))
    · change mappedBytes (view g s5) (address f 40) 8 = p.returnPC
      rw [show mappedBytes (view g s5) (address f 40) 8 = mappedBytes (view g s4) (address f 40) 8 from
        stackKeepsWord entry s4 2 5 (by decide) (by decide) (by decide) p.written]
      rw [show mappedBytes (view g s4) (address f 40) 8 = mappedBytes (view g s3) (address f 40) 8 from
        stackKeepsWord entry s3 1 5 (by decide) (by decide) (by decide) p.dst]
      rw [show mappedBytes (view g s3) (address f 40) 8 = mappedBytes (view g s2) (address f 40) 8 from
        stackKeepsWord entry s2 0 5 (by decide) (by decide) (by decide) p.src]
      exact wordReadBack g s1 _ p.returnPC (entry.physicalWord _ (.inr ⟨5, by decide, rfl⟩))
  · intro a outside
    change liveByte g s5 a = liveByte g s1 a
    have notSlot (j : Nat) (hj : j < 6) : ¬ (Quic.DerIntPut.region (address f (8 * j)) 8).Contains a := by
      intro owns
      exact outside (Quic.DerIntPut.contains_subregion entry.geometry.stackValid
        (show 8 * j < 48 by omega) (show 8 * j + 8 ≤ 48 by omega) owns)
    exact (stackPatch entry s4 2 (by decide) p.written a (notSlot 2 (by decide))).trans
      ((stackPatch entry s3 1 (by decide) p.dst a (notSlot 1 (by decide))).trans
      ((stackPatch entry s2 0 (by decide) p.src a (notSlot 0 (by decide))).trans
        (stackPatch entry s1 5 (by decide) p.returnPC a (notSlot 5 (by decide)))))

end Quic.DerSigPut.RISCV64
