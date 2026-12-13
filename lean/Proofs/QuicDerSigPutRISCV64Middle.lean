import Proofs.QuicDerSigPutRISCV64Integer
import Proofs.QuicDerSigPutRISCV64Presence

set_option maxRecDepth 2500
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address address_zero event readAt sites)
open Quic.DerIntPut.RISCV64 (Guest r view advance inStage)
open Quic.Put24.Contract (Load)

def middleTrace (b f : Address) : List Access :=
  [readAt b 18 (address f 0) 8, event b 20,
    readAt b 24 (address f 8) 8, readAt b 26 (address f 24) 8] ++ sites b [28,30,32,34]

theorem middle {l a : Load .linuxRV} {g : Guest} {u : RAMMachine} {t : Guest}
    (entry : Loaded l g) (first : Called l a g u t false)
    (ready : NestedReady l.actualEntry (key l g) g u false)
    (saved : SavedWords (key l g) g t.machine) :
    let p := key l g
    ∃ v : RAMMachine, Executes (middleTrace l.actualEntry (p.stackBase .linuxRV)) t.machine v ∧
      NestedReady l.actualEntry p g v true ∧ v.mem = t.machine.mem := by
  dsimp only
  let p := key l g
  let b := l.actualEntry
  let f := p.stackBase .linuxRV
  let n := BitVec.ofNat 64 p.r.bytes
  let s0 := t.machine
  have p0 : s0.regs.get? .PC = some (address b 18) := first.pcret
  have f0 := first.active
  have x0_2 : s0.regs.get? .x2 = some f := first.sp
  let s1 := advance s0 .x10 (p.src) (address b 20)
  have f1 := f0.advance .x10 (p.src) (address b 20) (by simp [ScratchRegister])
  have e1 : Executes [readAt b 18 (address f 0) 8] s0 s1 := by
    have ptr : (rX_bits (r 2)).run s0 =
        .ok (f) s0 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x0_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s0 .nextPC next) =
        .ok (f) (put s0 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x0_2)]
    have run := stepLoadWord entry f0.frame (by decide : 18 ∈ offsetsRISCV64) rfl p0
      f (address f 0) rfl ptr ptrStage (q := .x10) rfl (by decide) (by intros; rfl)
      (fun v fr => entry.stackRead v fr 0 (by decide))
      (stackWordAligned entry 0 (by decide)) f0.x1 f0.x2
    have value : mappedBytes (view g s0) (address f 0) 8 = p.src := saved.first
    change Executes [readAt b 18 (address f 0) 8] s0
      (advance s0 .x10 (mappedBytes (view g s0) (address f 0) 8) (address b 20)) at run
    rwa [value] at run
  have p1 : s1.regs.get? .PC = some (address b 20) := read_put _ _ _
  have x1_2 : s1.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x0_2
  have x1_10 : s1.regs.get? .x10 = some (p.src) := afterAdvance _ _ (by decide)
  let s2 := advance s1 .x10 (address p.src 32) (address b 24)
  have f2 := f1.advance .x10 (address p.src 32) (address b 24) (by simp [ScratchRegister])
  have e2 : Executes [event b 20] s1 s2 := by
    have rd (next : Address) : (rX_bits (r 10)).run (put s1 .nextPC next) =
        .ok (p.src) (put s1 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x10 _ (inStage _ _ _ _ (by decide) x1_10)]
    exact stepAdd entry f1.frame (by decide : 20 ∈ offsetsRISCV64) rfl p1
      (p.src) (q := .x10) rfl (by decide) rd (by intros; rfl)
  have p2 : s2.regs.get? .PC = some (address b 24) := read_put _ _ _
  have x2_2 : s2.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x1_2
  have x2_10 : s2.regs.get? .x10 = some (address p.src 32) := afterAdvance _ _ (by decide)
  let s3 := advance s2 .x11 (p.dst) (address b 26)
  have f3 := f2.advance .x11 (p.dst) (address b 26) (by simp [ScratchRegister])
  have e3 : Executes [readAt b 24 (address f 8) 8] s2 s3 := by
    have ptr : (rX_bits (r 2)).run s2 =
        .ok (f) s2 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x2_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s2 .nextPC next) =
        .ok (f) (put s2 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x2_2)]
    have run := stepLoadWord entry f2.frame (by decide : 24 ∈ offsetsRISCV64) rfl p2
      f (address f 8) rfl ptr ptrStage (q := .x11) rfl (by decide) (by intros; rfl)
      (fun v fr => entry.stackRead v fr 1 (by decide))
      (stackWordAligned entry 1 (by decide)) f2.x1 f2.x2
    have value : mappedBytes (view g s2) (address f 8) 8 = p.dst := saved.dst
    change Executes [readAt b 24 (address f 8) 8] s2
      (advance s2 .x11 (mappedBytes (view g s2) (address f 8) 8) (address b 26)) at run
    rwa [value] at run
  have p3 : s3.regs.get? .PC = some (address b 26) := read_put _ _ _
  have x3_2 : s3.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x2_2
  have x3_10 : s3.regs.get? .x10 = some (address p.src 32) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x2_10
  have x3_11 : s3.regs.get? .x11 = some (p.dst) := afterAdvance _ _ (by decide)
  let s4 := advance s3 .x13 (n) (address b 28)
  have f4 := f3.advance .x13 (n) (address b 28) (by simp [ScratchRegister])
  have e4 : Executes [readAt b 26 (address f 24) 8] s3 s4 := by
    have ptr : (rX_bits (r 2)).run s3 =
        .ok (f) s3 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x3_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s3 .nextPC next) =
        .ok (f) (put s3 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x3_2)]
    have run := stepLoadWord entry f3.frame (by decide : 26 ∈ offsetsRISCV64) rfl p3
      f (address f 24) rfl ptr ptrStage (q := .x13) rfl (by decide) (by intros; rfl)
      (fun v fr => entry.stackRead v fr 3 (by decide))
      (stackWordAligned entry 3 (by decide)) f3.x1 f3.x2
    have value : mappedBytes (view g s3) (address f 24) 8 = n := first.count
    change Executes [readAt b 26 (address f 24) 8] s3
      (advance s3 .x13 (mappedBytes (view g s3) (address f 24) 8) (address b 28)) at run
    rwa [value] at run
  have p4 : s4.regs.get? .PC = some (address b 28) := read_put _ _ _
  have x4_2 : s4.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x3_2
  have x4_10 : s4.regs.get? .x10 = some (address p.src 32) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x3_10
  have x4_11 : s4.regs.get? .x11 = some (p.dst) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x3_11
  have x4_13 : s4.regs.get? .x13 = some (n) := afterAdvance _ _ (by decide)
  let s5 := advance s4 .x11 (address p.dst 2) (address b 30)
  have f5 := f4.advance .x11 (address p.dst 2) (address b 30) (by simp [ScratchRegister])
  have e5 : Executes [event b 28] s4 s5 := by
    have rd (next : Address) : (rX_bits (r 11)).run (put s4 .nextPC next) =
        .ok (p.dst) (put s4 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ (inStage _ _ _ _ (by decide) x4_11)]
    exact stepAdd entry f4.frame (by decide : 28 ∈ offsetsRISCV64) rfl p4
      (p.dst) (q := .x11) rfl (by decide) rd (by intros; rfl)
  have p5 : s5.regs.get? .PC = some (address b 30) := read_put _ _ _
  have x5_2 : s5.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x4_2
  have x5_10 : s5.regs.get? .x10 = some (address p.src 32) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x4_10
  have x5_11 : s5.regs.get? .x11 = some (address p.dst 2) := afterAdvance _ _ (by decide)
  have x5_13 : s5.regs.get? .x13 = some (n) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x4_13
  let s6 := advance s5 .x11 (address p.dst (2 + p.r.bytes)) (address b 32)
  have f6 := f5.advance .x11 (address p.dst (2 + p.r.bytes)) (address b 32) (by simp [ScratchRegister])
  have e6 : Executes [event b 30] s5 s6 := by
    have lhs (next : Address) : (rX_bits (r 11)).run (put s5 .nextPC next) =
        .ok (address p.dst 2) (put s5 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ (inStage _ _ _ _ (by decide) x5_11)]
    have rhs (next : Address) : (rX_bits (r 13)).run (put s5 .nextPC next) =
        .ok (n) (put s5 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x13 _ (inStage _ _ _ _ (by decide) x5_13)]
    have run := stepAddRegister entry f5.frame (by decide : 30 ∈ offsetsRISCV64) rfl p5
      (address p.dst 2) n (q := .x11) rfl (by decide) lhs rhs (by intros; rfl)
    have total : address p.dst 2 + n = address p.dst (2 + p.r.bytes) := by
      simp [address, n, BitVec.ofNat_add, BitVec.add_assoc]
    change Executes [event b 30] s5 (advance s5 .x11 (address p.dst 2 + n) (address b 32)) at run
    rwa [total] at run
  have p6 : s6.regs.get? .PC = some (address b 32) := read_put _ _ _
  have x6_2 : s6.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x5_2
  have x6_10 : s6.regs.get? .x10 = some (address p.src 32) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x5_10
  have x6_11 : s6.regs.get? .x11 = some (address p.dst (2 + p.r.bytes)) := afterAdvance _ _ (by decide)
  have x6_13 : s6.regs.get? .x13 = some (n) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x5_13
  let s7 := advance s6 .x12 (address f 32) (address b 34)
  have f7 := f6.advance .x12 (address f 32) (address b 34) (by simp [ScratchRegister])
  have e7 : Executes [event b 32] s6 s7 := by
    have rd (next : Address) : (rX_bits (r 2)).run (put s6 .nextPC next) =
        .ok (f) (put s6 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x6_2)]
    exact stepAdd entry f6.frame (by decide : 32 ∈ offsetsRISCV64) rfl p6
      (f) (q := .x12) rfl (by decide) rd (by intros; rfl)
  have p7 : s7.regs.get? .PC = some (address b 34) := read_put _ _ _
  have x7_2 : s7.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_2
  have x7_10 : s7.regs.get? .x10 = some (address p.src 32) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_10
  have x7_11 : s7.regs.get? .x11 = some (address p.dst (2 + p.r.bytes)) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_11
  have x7_13 : s7.regs.get? .x13 = some (n) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x6_13
  have x7_12 : s7.regs.get? .x12 = some (address f 32) := afterAdvance _ _ (by decide)
  let v := put (put (put s7 .nextPC (nestedEntry l)) .x1 (address b 38)) .PC (nestedEntry l)
  have target : address b 34 + sign_extend (m := 64) (-130#21) = nestedEntry l := by
    change b + 34#64 + (-130#64) = b - 96#64
    bv_omega
  have align : Sail.BitVec.access (nestedEntry l) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    change (b - 96#64).toNat % 2 = 0
    have atBase : b.toNat % 4 = 0 := entry.entryAligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e8 := stepCall entry f7.frame (by decide : 34 ∈ offsetsRISCV64) rfl p7 target align
  have fv : Active g v := ((f7.update .nextPC (nestedEntry l) (by simp [ScratchRegister])).update
    .x1 (address b 38) (.inr (.inl rfl))).update .PC (nestedEntry l) (by simp [ScratchRegister])
  have keep {q : Register} (h1 : q ≠ .PC) (h2 : q ≠ .nextPC) (h3 : q ≠ .x1) :
      v.regs.get? q = s7.regs.get? q := by
    unfold v
    rw [read_put_other _ _ _ _ h1, read_put_other _ _ _ _ h3, read_put_other _ _ _ _ h2]
  refine ⟨v, e1.append (e2.append (e3.append (e4.append (e5.append (e6.append (e7.append e8)))))), ?_, rfl⟩
  refine ⟨fv, read_put _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)).trans (read_put _ _ _)
  · exact (keep (by decide) (by decide) (by decide)).trans x7_2
  · exact (keep (by decide) (by decide) (by decide)).trans x7_10
  · exact (keep (by decide) (by decide) (by decide)).trans x7_11
  · exact (keep (by decide) (by decide) (by decide)).trans x7_12
  · intro q member
    have r := first.run
    rw [← first.sameKey] at r
    have preserved := integerPresence first.loaded r.2.1 (fun _ h => h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [keep (by decide) (by decide) (by decide), x7_13]
      rfl
    all_goals
      rw [keep (by decide) (by decide) (by decide)]
      repeat rw [afterAdvanceKeep _ _ (by decide) (by decide) (by decide)]
      exact preserved _ (ready.scratch _ (by simp))

end Quic.DerSigPut.RISCV64
