import Proofs.QuicV2RISCV64Invoke

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.CloseTimer.RISCV64 (add_immediate jump_link run_store_word)
abbrev rx (i : BitVec 5) : regidx := .Regidx i

theorem x2 {v : Address} (e : m.regs.get? .x2 = some v) :
    (rX_bits (rx 2)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ e]

theorem x5 {v : Address} (e : m.regs.get? .x5 = some v) :
    (rX_bits (rx 5)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ e]

theorem x9 {v : Address} (e : m.regs.get? .x9 = some v) :
    (rX_bits (rx 9)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x9 _ e]

theorem x10 {v : Address} (e : m.regs.get? .x10 = some v) :
    (rX_bits (rx 10)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ e]

theorem x11 {v : Address} (e : m.regs.get? .x11 = some v) :
    (rX_bits (rx 11)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ e]

theorem x12 {v : Address} (e : m.regs.get? .x12 = some v) :
    (rX_bits (rx 12)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x12 _ e]

theorem x13 {v : Address} (e : m.regs.get? .x13 = some v) :
    (rX_bits (rx 13)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x13 _ e]

theorem x14 {v : Address} (e : m.regs.get? .x14 = some v) :
    (rX_bits (rx 14)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x14 _ e]

theorem x15 {v : Address} (e : m.regs.get? .x15 = some v) :
    (rX_bits (rx 15)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x15 _ e]

theorem x16 {v : Address} (e : m.regs.get? .x16 = some v) :
    (rX_bits (rx 16)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x16 _ e]

theorem x17 {v : Address} (e : m.regs.get? .x17 = some v) :
    (rX_bits (rx 17)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x17 _ e]

theorem x18 {v : Address} (e : m.regs.get? .x18 = some v) :
    (rX_bits (rx 18)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ e]

theorem x19 {v : Address} (e : m.regs.get? .x19 = some v) :
    (rX_bits (rx 19)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ e]

theorem x20 {v : Address} (e : m.regs.get? .x20 = some v) :
    (rX_bits (rx 20)).run m = .ok v m := by
  simp [rx,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x20 _ e]

theorem aluAdd {a b : Address} (i j k : regidx)
    (l : (rX_bits i).run m = .ok a m) (r : (rX_bits j).run m = .ok b m)
    (w : (wX_bits k (a+b)).run m = .ok () t) :
    (execute_RTYPE j i k .ADD).run m = .ok (.Retire_Success ()) t := by
  simp only [execute_RTYPE,run_bind,run_pure,l,r]
  erw [w]
  rfl

theorem aluSub {a b : Address} (i j k : regidx)
    (l : (rX_bits i).run m = .ok a m) (r : (rX_bits j).run m = .ok b m)
    (w : (wX_bits k (a-b)).run m = .ok () t) :
    (execute_RTYPE j i k .SUB).run m = .ok (.Retire_Success ()) t := by
  simp only [execute_RTYPE,run_bind,run_pure,l,r]
  erw [w]
  rfl

theorem loadStack (h : Grants g) (f : Frame g m) (sp : m.regs.get? .x2 = some g.fp)
    (i : Nat) (hi : i < 20) (imm : BitVec 12)
    (addr : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * i)) (dst : regidx)
    (write : (wX_bits dst (g.word m (slot g (8 * i)))).run m = .ok () t) :
    (execute_LOAD imm (rx 2) dst false 8).run m = .ok (.Retire_Success ()) t := by
  have read := safeLoad h f (off := BitVec.ofNat 64 (8 * i)) (rx 2) (x2 sp)
    (.inr (.inr (.inl ⟨rfl,i,hi,rfl⟩))) (h.align hi)
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run m = .ok () m := rfl
  simp only [execute_LOAD,run_bind,width,addr]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false (g.word m (slot g (8 * i))) = g.word m (slot g (8 * i)) from BitVec.signExtend_eq _,write]
  rfl

def phase (g : Guest) (m : RAMMachine) (i : Nat) := put m .nextPC (spot g i)
def assign (g : Guest) (m : RAMMachine) (i : Nat) (r : Register) (v : RegisterType r) :=
  put (put (phase g m i) r v) .PC (spot g i)
def go (g : Guest) (m : RAMMachine) (i : Nat) := put (phase g m i) .PC (spot g i)

theorem Safe.phaseAt (f : Safe g m) (i : Nat) : Safe g (phase g m i) := f.set _ _ (by decide) (by decide)
theorem Safe.assignAt (f : Safe g m) (i : Nat) (r : Register) (v : RegisterType r)
    (hr : changed r) (ns : r ≠ .x2) : Safe g (assign g m i r v) :=
  ((f.phaseAt i).set _ _ hr ns).set _ _ (by decide) (by decide)

theorem ret (h : Grants g) (f : Frame g m) {i : Nat} (pc : At g m i)
    (j : Nat) (inRange : j < sites.length) (off : sites[j].offset = i)
    (even : i % 2 = 0) (hi : i < 186)
    (fall : Nat) (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dest : Address)
    (step : (executeBody sites[j].decoded).run (phase g m fall) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some dest) :
    (retireFetched executeBody).run m = .ok true (put t .PC dest) := by
  have aligned : Sail.BitVec.access (spot g i) 0 = 0#1 := by
    have a := h.even (i/2) (by omega)
    rw [show 2*(i/2) = i by omega] at a
    exact a
  have granules := h.instruction _ f _ (List.getElem_mem inRange)
  rw [off] at granules
  apply retire_mapped executeBody (g.view m) m t _ _ _ (List.getElem_mem inRange) pc aligned
    (h.zca _ f) (h.landing _ f) _ _ next
  · rw [off]; exact granules
  · rw [off]
    rw [← inc] at step
    unfold phase at step
    unfold spot relativeAddress at step ⊢
    cases test : isRVC (halfword i) <;> simp only [test,Bool.false_eq_true,if_false,if_true,BitVec.ofNat_add,BitVec.add_assoc] at step ⊢ <;> exact step

theorem linked (h : Grants g) : g.leaf = g.base - 48032 := by
  unfold Guest.leaf Linked.leaf Guest.base
  rw [g.l.entryIdentity,h.loaded.1.entry]
  change 0x4ea70#64 + g.l.slide = 0x5a610#64 + g.l.slide - 48032
  bv_omega

end Quic.V2.RISCV64
