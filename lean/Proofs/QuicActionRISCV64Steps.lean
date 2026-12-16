import Proofs.QuicActionRISCV64Control

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {x : Guest} {s : RAMMachine}

theorem step0 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 0)) {a : Address} (ha : s.regs.get? .x10 = some a)
    (same : s.mem = x.machine.mem)
    (grant : (address a 16,8) ∈ expectedReads .linuxRV (key l x))
    (align : (address a 16).toNat % 8 = 0) :
    Walk (continuation l) [readAt l.actualEntry 0 4 (address a 16)] s
      (advance s (address l.actualEntry 4) .x5 (word x (address a 16))) := by
  let q := put s .nextPC (address l.actualEntry 4)
  have fq := Fr.stage f (address l.actualEntry 4)
  have ra : (rX_bits (r 10)).run q = .ok a q :=
    read10 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 0) (width 0) (op 0)).run s =
      .ok (readAt l.actualEntry 0 4 (address a 16)) s := by
    change (do
      let base ← rX_bits (r 10)
      pure (InstructionEvent.mk (address l.actualEntry 0)
        (if (address l.actualEntry 0).toNat % 4 = 0 then 4 else 4)
        (some (base + 16, 8)) none ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read10 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 0)).run q =
      .ok (.Retire_Success ()) (put q .x5 (word x (address a 16))) := by
    have loaded := load64 h fq same (r 10) a 16 ra grant align
    change (execute_LOAD 16 (r 10) (r 5) false 8).run q = _
    have widthOK : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    simp only [execute_LOAD, run_bind, widthOK]
    erw [loaded]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run q = _
    rw [signedWord]
    rfl
  exact one h f 0 4 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step4 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 4)) {a : Address} (ha : s.regs.get? .x10 = some a)
    (same : s.mem = x.machine.mem)
    (grant : (address a 0,8) ∈ expectedReads .linuxRV (key l x))
    (align : (address a 0).toNat % 8 = 0) :
    Walk (continuation l) [readAt l.actualEntry 4 4 (address a 0)] s
      (advance s (address l.actualEntry 8) .x6 (word x (address a 0))) := by
  let q := put s .nextPC (address l.actualEntry 8)
  have fq := Fr.stage f (address l.actualEntry 8)
  have ra : (rX_bits (r 10)).run q = .ok a q :=
    read10 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 4) (width 4) (op 4)).run s =
      .ok (readAt l.actualEntry 4 4 (address a 0)) s := by
    change (do
      let base ← rX_bits (r 10)
      pure (InstructionEvent.mk (address l.actualEntry 4)
        (if (address l.actualEntry 4).toNat % 4 = 0 then 4 else 4)
        (some (base + 0, 8)) none ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read10 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 4)).run q =
      .ok (.Retire_Success ()) (put q .x6 (word x (address a 0))) := by
    have loaded := load64 h fq same (r 10) a 0 ra grant align
    change (execute_LOAD 0 (r 10) (r 6) false 8).run q = _
    have widthOK : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    simp only [execute_LOAD, run_bind, widthOK]
    erw [loaded]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run q = _
    rw [signedWord]
    rfl
  exact one h f 4 8 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step8 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 8)) {a : Address} (ha : s.regs.get? .x5 = some a) :
    Walk (continuation l) [ordinary l.actualEntry 8 4] s
      (advance s (address l.actualEntry 12) .x7 (a + 24)) := by
  let q := put s .nextPC (address l.actualEntry 12)
  have fq := Fr.stage f (address l.actualEntry 12)
  have ra : (rX_bits (r 5)).run q = .ok a q :=
    read5 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 8) (width 8) (op 8)).run s =
      .ok (ordinary l.actualEntry 8 4) s := by
    change (pure (ordinary l.actualEntry 8
      (if (address l.actualEntry 8).toNat % 4 = 0 then 4 else 4)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 8)).run q =
      .ok (.Retire_Success ()) (put q .x7 (a + 24)) := by
    change (execute_ITYPE (24) (r 5) (r 7) .ADDI).run q = _
    simp only [execute_ITYPE, run_bind, run_pure, ra, BitVec.sub_eq_add_neg]
    rfl
  exact one h f 8 12 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step12 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 12)) {a : Address} (ha : s.regs.get? .x6 = some a) {b : Address} (hb : s.regs.get? .x7 = some b) :
    Walk (continuation l) [ordinary l.actualEntry 12 4] s
      (advance s (address l.actualEntry 16) .x6 (a - b)) := by
  let q := put s .nextPC (address l.actualEntry 16)
  have fq := Fr.stage f (address l.actualEntry 16)
  have ra : (rX_bits (r 6)).run q = .ok a q :=
    read6 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 7)).run q = .ok b q :=
    read7 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 12) (width 12) (op 12)).run s =
      .ok (ordinary l.actualEntry 12 4) s := by
    change (pure (ordinary l.actualEntry 12
      (if (address l.actualEntry 12).toNat % 4 = 0 then 4 else 4)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 12)).run q =
      .ok (.Retire_Success ()) (put q .x6 (a - b)) := by
    change (execute_RTYPE (r 7) (r 6) (r 6) .SUB).run q = _
    simp only [execute_RTYPE, run_bind, run_pure, ra, rb]
    rfl
  exact one h f 12 16 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step16 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 16)) {a : Address} (ha : s.regs.get? .x11 = some a)
    (same : s.mem = x.machine.mem)
    (grant : (address a 8,8) ∈ expectedReads .linuxRV (key l x))
    (align : (address a 8).toNat % 8 = 0) :
    Walk (continuation l) [readAt l.actualEntry 16 4 (address a 8)] s
      (advance s (address l.actualEntry 18) .x13 (word x (address a 8))) := by
  let q := put s .nextPC (address l.actualEntry 18)
  have fq := Fr.stage f (address l.actualEntry 18)
  have ra : (rX_bits (r 11)).run q = .ok a q :=
    read11 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 16) (width 16) (op 16)).run s =
      .ok (readAt l.actualEntry 16 4 (address a 8)) s := by
    change (do
      let base ← rX_bits (r 11)
      pure (InstructionEvent.mk (address l.actualEntry 16)
        (if (address l.actualEntry 16).toNat % 4 = 0 then 4 else 2)
        (some (base + 8, 8)) none ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read11 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 16)).run q =
      .ok (.Retire_Success ()) (put q .x13 (word x (address a 8))) := by
    have loaded := load64 h fq same (r 11) a 8 ra grant align
    change (execute_LOAD 8 (r 11) (r 13) false 8).run q = _
    have widthOK : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    simp only [execute_LOAD, run_bind, widthOK]
    erw [loaded]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run q = _
    rw [signedWord]
    rfl
  exact one h f 16 18 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step18 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 18)) {a : Address} (ha : s.regs.get? .x6 = some a) {b : Address} (hb : s.regs.get? .x13 = some b) :
    Walk (continuation l) [ordinary l.actualEntry 18 4] s
      (moved s (address l.actualEntry (if branchCond a b .BLTU then 62 else 22))) := by
  let q := put s .nextPC (address l.actualEntry 22)
  have fq := Fr.stage f (address l.actualEntry 22)
  have ra : (rX_bits (r 6)).run q = .ok a q :=
    read6 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 13)).run q = .ok b q :=
    read13 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 18) (width 18) (op 18)).run s =
      .ok (ordinary l.actualEntry 18 4) s := by
    change (pure (ordinary l.actualEntry 18
      (if (address l.actualEntry 18).toNat % 4 = 0 then 4 else 4)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  exact branch h f 18 22 62 (by decide) rfl (by decide) pc (44) (by decide +kernel)
    .BLTU (by simp) (r 6) (r 13) a b rfl ra rb obs

theorem step22 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 22)) {a : Address} (ha : s.regs.get? .x11 = some a)
    (same : s.mem = x.machine.mem)
    (grant : (address a 0,8) ∈ expectedReads .linuxRV (key l x))
    (align : (address a 0).toNat % 8 = 0) :
    Walk (continuation l) [readAt l.actualEntry 22 2 (address a 0)] s
      (advance s (address l.actualEntry 24) .x14 (word x (address a 0))) := by
  let q := put s .nextPC (address l.actualEntry 24)
  have fq := Fr.stage f (address l.actualEntry 24)
  have ra : (rX_bits (r 11)).run q = .ok a q :=
    read11 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 22) (width 22) (op 22)).run s =
      .ok (readAt l.actualEntry 22 2 (address a 0)) s := by
    change (do
      let base ← rX_bits (r 11)
      pure (InstructionEvent.mk (address l.actualEntry 22)
        (if (address l.actualEntry 22).toNat % 4 = 0 then 4 else 2)
        (some (base + 0, 8)) none ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read11 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 22)).run q =
      .ok (.Retire_Success ()) (put q .x14 (word x (address a 0))) := by
    have loaded := load64 h fq same (r 11) a 0 ra grant align
    change (execute_LOAD 0 (r 11) (r 14) false 8).run q = _
    have widthOK : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    simp only [execute_LOAD, run_bind, widthOK]
    erw [loaded]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run q = _
    rw [signedWord]
    rfl
  exact one h f 22 24 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step24 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 24)) {a : Address} (ha : s.regs.get? .x10 = some a) {b : Address} (hb : s.regs.get? .x7 = some b) :
    Walk (continuation l) [ordinary l.actualEntry 24 4] s
      (advance s (address l.actualEntry 28) .x15 (a + b)) := by
  let q := put s .nextPC (address l.actualEntry 28)
  have fq := Fr.stage f (address l.actualEntry 28)
  have ra : (rX_bits (r 10)).run q = .ok a q :=
    read10 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 7)).run q = .ok b q :=
    read7 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 24) (width 24) (op 24)).run s =
      .ok (ordinary l.actualEntry 24 4) s := by
    change (pure (ordinary l.actualEntry 24
      (if (address l.actualEntry 24).toNat % 4 = 0 then 4 else 4)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 24)).run q =
      .ok (.Retire_Success ()) (put q .x15 (a + b)) := by
    change (execute_RTYPE (r 7) (r 10) (r 15) .ADD).run q = _
    simp only [execute_RTYPE, run_bind, run_pure, ra, rb]
    rfl
  exact one h f 24 28 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step28 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 28)) {a : Address} (ha : s.regs.get? .x15 = some a) {b : Address} (hb : s.regs.get? .x13 = some b)
    (grant : (address a 0,8) ∈ expectedWrites (key l x))
    (align : (address a 0).toNat % 8 = 0) :
    Walk (continuation l) [writeAt l.actualEntry 28 4 (address a 0)] s
      (stored s (address l.actualEntry 30) (x.physical (address a 0)) b) := by
  let q := put s .nextPC (address l.actualEntry 30)
  have fq := Fr.stage f (address l.actualEntry 30)
  have ra : (rX_bits (r 15)).run q = .ok a q :=
    read15 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 13)).run q = .ok b q :=
    read13 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 28) (width 28) (op 28)).run s =
      .ok (writeAt l.actualEntry 28 4 (address a 0)) s := by
    change (do
      let base ← rX_bits (r 15)
      pure (InstructionEvent.mk (address l.actualEntry 28)
        (if (address l.actualEntry 28).toNat % 4 = 0 then 4 else 2)
        none (some (base + 0, 8)) ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read15 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 28)).run q =
      .ok (.Retire_Success ()) (patchWord q (x.physical (address a 0)) b) :=
    store64 h fq (r 15) (r 13) a b 0 ra rb grant align
  exact one h f 28 30 (by decide) rfl pc obs act (by rw [regsPatch]; exact read_put _ _ _)

theorem step30 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 30)) {a : Address} (ha : s.regs.get? .x15 = some a) {b : Address} (hb : s.regs.get? .x14 = some b)
    (grant : (address a 8,8) ∈ expectedWrites (key l x))
    (align : (address a 8).toNat % 8 = 0) :
    Walk (continuation l) [writeAt l.actualEntry 30 2 (address a 8)] s
      (stored s (address l.actualEntry 32) (x.physical (address a 8)) b) := by
  let q := put s .nextPC (address l.actualEntry 32)
  have fq := Fr.stage f (address l.actualEntry 32)
  have ra : (rX_bits (r 15)).run q = .ok a q :=
    read15 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 14)).run q = .ok b q :=
    read14 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 30) (width 30) (op 30)).run s =
      .ok (writeAt l.actualEntry 30 2 (address a 8)) s := by
    change (do
      let base ← rX_bits (r 15)
      pure (InstructionEvent.mk (address l.actualEntry 30)
        (if (address l.actualEntry 30).toNat % 4 = 0 then 4 else 2)
        none (some (base + 8, 8)) ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read15 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 30)).run q =
      .ok (.Retire_Success ()) (patchWord q (x.physical (address a 8)) b) :=
    store64 h fq (r 15) (r 14) a b 8 ra rb grant align
  exact one h f 30 32 (by decide) rfl pc obs act (by rw [regsPatch]; exact read_put _ _ _)

theorem step32 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 32)) {a : Address} (ha : s.regs.get? .x5 = some a) {b : Address} (hb : s.regs.get? .x13 = some b) :
    Walk (continuation l) [ordinary l.actualEntry 32 4] s
      (advance s (address l.actualEntry 34) .x5 (a + b)) := by
  let q := put s .nextPC (address l.actualEntry 34)
  have fq := Fr.stage f (address l.actualEntry 34)
  have ra : (rX_bits (r 5)).run q = .ok a q :=
    read5 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 13)).run q = .ok b q :=
    read13 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 32) (width 32) (op 32)).run s =
      .ok (ordinary l.actualEntry 32 4) s := by
    change (pure (ordinary l.actualEntry 32
      (if (address l.actualEntry 32).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 32)).run q =
      .ok (.Retire_Success ()) (put q .x5 (a + b)) := by
    change (execute_RTYPE (r 13) (r 5) (r 5) .ADD).run q = _
    simp only [execute_RTYPE, run_bind, run_pure, ra, rb]
    rfl
  exact one h f 32 34 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step34 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 34)) {a : Address} (ha : s.regs.get? .x15 = some a) :
    Walk (continuation l) [ordinary l.actualEntry 34 2] s
      (advance s (address l.actualEntry 36) .x15 (a + 16)) := by
  let q := put s .nextPC (address l.actualEntry 36)
  have fq := Fr.stage f (address l.actualEntry 36)
  have ra : (rX_bits (r 15)).run q = .ok a q :=
    read15 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 34) (width 34) (op 34)).run s =
      .ok (ordinary l.actualEntry 34 2) s := by
    change (pure (ordinary l.actualEntry 34
      (if (address l.actualEntry 34).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 34)).run q =
      .ok (.Retire_Success ()) (put q .x15 (a + 16)) := by
    change (execute_ITYPE (16) (r 15) (r 15) .ADDI).run q = _
    simp only [execute_ITYPE, run_bind, run_pure, ra, BitVec.sub_eq_add_neg]
    rfl
  exact one h f 34 36 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step36 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 36)) {a : Address} (ha : s.regs.get? .x13 = some a) :
    Walk (continuation l) [ordinary l.actualEntry 36 4] s
      (advance s (address l.actualEntry 38) .x13 (a - 16)) := by
  let q := put s .nextPC (address l.actualEntry 38)
  have fq := Fr.stage f (address l.actualEntry 38)
  have ra : (rX_bits (r 13)).run q = .ok a q :=
    read13 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 36) (width 36) (op 36)).run s =
      .ok (ordinary l.actualEntry 36 4) s := by
    change (pure (ordinary l.actualEntry 36
      (if (address l.actualEntry 36).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 36)).run q =
      .ok (.Retire_Success ()) (put q .x13 (a - 16)) := by
    change (execute_ITYPE (-16) (r 13) (r 13) .ADDI).run q = _
    simp only [execute_ITYPE, run_bind, run_pure, ra, BitVec.sub_eq_add_neg]
    rfl
  exact one h f 36 38 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step38 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 38)) {a : Address} (ha : s.regs.get? .x13 = some a) :
    Walk (continuation l) [ordinary l.actualEntry 38 2] s
      (moved s (address l.actualEntry (if branchCond a 0 .BEQ then 50 else 40))) := by
  let q := put s .nextPC (address l.actualEntry 40)
  have fq := Fr.stage f (address l.actualEntry 40)
  have ra : (rX_bits (r 13)).run q = .ok a q :=
    read13 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 38) (width 38) (op 38)).run s =
      .ok (ordinary l.actualEntry 38 2) s := by
    change (pure (ordinary l.actualEntry 38
      (if (address l.actualEntry 38).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  exact branch h f 38 40 50 (by decide) rfl (by decide) pc (12) (by decide +kernel)
    .BEQ (by simp) (r 13) (r 0) a 0 rfl ra rfl obs

theorem step40 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 40)) {a : Address} (ha : s.regs.get? .x15 = some a)
    (grant : (address a 0,8) ∈ expectedWrites (key l x))
    (align : (address a 0).toNat % 8 = 0) :
    Walk (continuation l) [writeAt l.actualEntry 40 4 (address a 0)] s
      (stored s (address l.actualEntry 44) (x.physical (address a 0)) 0) := by
  let q := put s .nextPC (address l.actualEntry 44)
  have fq := Fr.stage f (address l.actualEntry 44)
  have ra : (rX_bits (r 15)).run q = .ok a q :=
    read15 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 40) (width 40) (op 40)).run s =
      .ok (writeAt l.actualEntry 40 4 (address a 0)) s := by
    change (do
      let base ← rX_bits (r 15)
      pure (InstructionEvent.mk (address l.actualEntry 40)
        (if (address l.actualEntry 40).toNat % 4 = 0 then 4 else 4)
        none (some (base + 0, 8)) ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read15 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 40)).run q =
      .ok (.Retire_Success ()) (patchWord q (x.physical (address a 0)) 0) :=
    store64 h fq (r 15) (r 0) a 0 0 ra rfl grant align
  exact one h f 40 44 (by decide) rfl pc obs act (by rw [regsPatch]; exact read_put _ _ _)

theorem step44 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 44)) {a : Address} (ha : s.regs.get? .x15 = some a) :
    Walk (continuation l) [ordinary l.actualEntry 44 4] s
      (advance s (address l.actualEntry 46) .x15 (a + 8)) := by
  let q := put s .nextPC (address l.actualEntry 46)
  have fq := Fr.stage f (address l.actualEntry 46)
  have ra : (rX_bits (r 15)).run q = .ok a q :=
    read15 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 44) (width 44) (op 44)).run s =
      .ok (ordinary l.actualEntry 44 4) s := by
    change (pure (ordinary l.actualEntry 44
      (if (address l.actualEntry 44).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 44)).run q =
      .ok (.Retire_Success ()) (put q .x15 (a + 8)) := by
    change (execute_ITYPE (8) (r 15) (r 15) .ADDI).run q = _
    simp only [execute_ITYPE, run_bind, run_pure, ra, BitVec.sub_eq_add_neg]
    rfl
  exact one h f 44 46 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step46 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 46)) {a : Address} (ha : s.regs.get? .x13 = some a) :
    Walk (continuation l) [ordinary l.actualEntry 46 2] s
      (advance s (address l.actualEntry 48) .x13 (a - 8)) := by
  let q := put s .nextPC (address l.actualEntry 48)
  have fq := Fr.stage f (address l.actualEntry 48)
  have ra : (rX_bits (r 13)).run q = .ok a q :=
    read13 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 46) (width 46) (op 46)).run s =
      .ok (ordinary l.actualEntry 46 2) s := by
    change (pure (ordinary l.actualEntry 46
      (if (address l.actualEntry 46).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 46)).run q =
      .ok (.Retire_Success ()) (put q .x13 (a - 8)) := by
    change (execute_ITYPE (-8) (r 13) (r 13) .ADDI).run q = _
    simp only [execute_ITYPE, run_bind, run_pure, ra, BitVec.sub_eq_add_neg]
    rfl
  exact one h f 46 48 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step48 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 48)) {a : Address} (ha : s.regs.get? .x13 = some a) :
    Walk (continuation l) [ordinary l.actualEntry 48 4] s
      (moved s (address l.actualEntry (if branchCond a 0 .BNE then 40 else 50))) := by
  let q := put s .nextPC (address l.actualEntry 50)
  have fq := Fr.stage f (address l.actualEntry 50)
  have ra : (rX_bits (r 13)).run q = .ok a q :=
    read13 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have obs : (observe (address l.actualEntry 48) (width 48) (op 48)).run s =
      .ok (ordinary l.actualEntry 48 4) s := by
    change (pure (ordinary l.actualEntry 48
      (if (address l.actualEntry 48).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  exact branch h f 48 50 40 (by decide) rfl (by decide) pc (-8) (by decide +kernel)
    .BNE (by simp) (r 13) (r 0) a 0 rfl ra rfl obs

theorem step50 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 50)) {a : Address} (ha : s.regs.get? .x10 = some a) {b : Address} (hb : s.regs.get? .x5 = some b)
    (grant : (address a 16,8) ∈ expectedWrites (key l x))
    (align : (address a 16).toNat % 8 = 0) :
    Walk (continuation l) [writeAt l.actualEntry 50 4 (address a 16)] s
      (stored s (address l.actualEntry 54) (x.physical (address a 16)) b) := by
  let q := put s .nextPC (address l.actualEntry 54)
  have fq := Fr.stage f (address l.actualEntry 54)
  have ra : (rX_bits (r 10)).run q = .ok a q :=
    read10 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 5)).run q = .ok b q :=
    read5 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 50) (width 50) (op 50)).run s =
      .ok (writeAt l.actualEntry 50 4 (address a 16)) s := by
    change (do
      let base ← rX_bits (r 10)
      pure (InstructionEvent.mk (address l.actualEntry 50)
        (if (address l.actualEntry 50).toNat % 4 = 0 then 4 else 4)
        none (some (base + 16, 8)) ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read10 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 50)).run q =
      .ok (.Retire_Success ()) (patchWord q (x.physical (address a 16)) b) :=
    store64 h fq (r 10) (r 5) a b 16 ra rb grant align
  exact one h f 50 54 (by decide) rfl pc obs act (by rw [regsPatch]; exact read_put _ _ _)

theorem step54 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 54)) {a : Address} (ha : s.regs.get? .x12 = some a) {b : Address} (hb : s.regs.get? .x7 = some b)
    (grant : (address a 0,8) ∈ expectedWrites (key l x))
    (align : (address a 0).toNat % 8 = 0) :
    Walk (continuation l) [writeAt l.actualEntry 54 4 (address a 0)] s
      (stored s (address l.actualEntry 58) (x.physical (address a 0)) b) := by
  let q := put s .nextPC (address l.actualEntry 58)
  have fq := Fr.stage f (address l.actualEntry 58)
  have ra : (rX_bits (r 12)).run q = .ok a q :=
    read12 ((read_put_other _ _ _ _ (by decide)).trans ha)
  have rb : (rX_bits (r 7)).run q = .ok b q :=
    read7 ((read_put_other _ _ _ _ (by decide)).trans hb)
  have obs : (observe (address l.actualEntry 54) (width 54) (op 54)).run s =
      .ok (writeAt l.actualEntry 54 4 (address a 0)) s := by
    change (do
      let base ← rX_bits (r 12)
      pure (InstructionEvent.mk (address l.actualEntry 54)
        (if (address l.actualEntry 54).toNat % 4 = 0 then 4 else 4)
        none (some (base + 0, 8)) ) : SailM InstructionEvent).run s = _
    simp only [run_bind, run_pure, read12 ha, fetchWidth h]
    rfl
  have act : (executeInstruction (op 54)).run q =
      .ok (.Retire_Success ()) (patchWord q (x.physical (address a 0)) b) :=
    store64 h fq (r 12) (r 7) a b 0 ra rb grant align
  exact one h f 54 58 (by decide) rfl pc obs act (by rw [regsPatch]; exact read_put _ _ _)

theorem step58 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 58)) :
    Walk (continuation l) [ordinary l.actualEntry 58 2] s
      (advance s (address l.actualEntry 60) .x10 (0)) := by
  let q := put s .nextPC (address l.actualEntry 60)
  have fq := Fr.stage f (address l.actualEntry 60)
  have obs : (observe (address l.actualEntry 58) (width 58) (op 58)).run s =
      .ok (ordinary l.actualEntry 58 2) s := by
    change (pure (ordinary l.actualEntry 58
      (if (address l.actualEntry 58).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 58)).run q =
      .ok (.Retire_Success ()) (put q .x10 (0)) := by
    rfl
  exact one h f 58 60 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step60 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 60)) :
    Walk (continuation l) [ordinary l.actualEntry 60 4] s
      (moved s (continuation l)) := by
  let q := put s .nextPC (address l.actualEntry 62)
  have fq := Fr.stage f (address l.actualEntry 62)
  have obs : (observe (address l.actualEntry 60) (width 60) (op 60)).run s =
      .ok (ordinary l.actualEntry 60 4) s := by
    change (pure (ordinary l.actualEntry 60
      (if (address l.actualEntry 60).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have link : q.regs.get? .x1 = some (continuation l) :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans h.link
  have act : (executeInstruction (op 60)).run q =
      .ok (.Retire_Success ()) (put q .nextPC (continuation l)) :=
    run_link_return q _ _ link (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAlign)
      (zca_of_frame fq.protectedFrame h.misa) (landing_disabled_of_frame fq.protectedFrame h.misa h.senvcfg h.menvcfg h.user)
  have run := one h f 60 62 (by decide) rfl pc obs act (read_put _ _ _)
  simpa only [q, putPut, moved] using run

theorem step62 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 62)) :
    Walk (continuation l) [ordinary l.actualEntry 62 2] s
      (advance s (address l.actualEntry 64) .x10 (1)) := by
  let q := put s .nextPC (address l.actualEntry 64)
  have fq := Fr.stage f (address l.actualEntry 64)
  have obs : (observe (address l.actualEntry 62) (width 62) (op 62)).run s =
      .ok (ordinary l.actualEntry 62 2) s := by
    change (pure (ordinary l.actualEntry 62
      (if (address l.actualEntry 62).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have act : (executeInstruction (op 62)).run q =
      .ok (.Retire_Success ()) (put q .x10 (1)) := by
    rfl
  exact one h f 62 64 (by decide) rfl pc obs act
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem step64 (h : Entry l x) (f : Fr x s)
    (pc : s.regs.get? .PC = some (address l.actualEntry 64)) :
    Walk (continuation l) [ordinary l.actualEntry 64 4] s
      (moved s (continuation l)) := by
  let q := put s .nextPC (address l.actualEntry 66)
  have fq := Fr.stage f (address l.actualEntry 66)
  have obs : (observe (address l.actualEntry 64) (width 64) (op 64)).run s =
      .ok (ordinary l.actualEntry 64 4) s := by
    change (pure (ordinary l.actualEntry 64
      (if (address l.actualEntry 64).toNat % 4 = 0 then 4 else 2)) : SailM InstructionEvent).run s = _
    rw [fetchWidth h]; rfl
  have link : q.regs.get? .x1 = some (continuation l) :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans h.link
  have act : (executeInstruction (op 64)).run q =
      .ok (.Retire_Success ()) (put q .nextPC (continuation l)) :=
    run_link_return q _ _ link (read_put _ _ _) (halfword_aligned_of_toNat _ h.returnAlign)
      (zca_of_frame fq.protectedFrame h.misa) (landing_disabled_of_frame fq.protectedFrame h.misa h.senvcfg h.menvcfg h.user)
  have run := one h f 64 66 (by decide) rfl pc obs act (read_put _ _ _)
  simpa only [q, putPut, moved] using run

end Quic.Action.RISCV64
