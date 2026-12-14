import Proofs.QuicCvPutRISCV64Fetch
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def MachineFrame (s : Guest) (t : RAMMachine) : Prop :=
  ProtectedFrame s.footprint s.machine t ∧
    {t with regs := s.machine.regs, mem := s.machine.mem} = s.machine

theorem MachineFrame.refl (s : Guest) : MachineFrame s s.machine :=
  ⟨frame_refl _ _, rfl⟩

theorem MachineFrame.advance {s : Guest} {t : RAMMachine} (f : MachineFrame s t)
    (reg : Register) (v : RegisterType reg) (a : Address) (scratch : ScratchRegister reg) :
    MachineFrame s (advance t reg v a) :=
  ⟨frame_trans f.1 (frameAdvance _ _ _ _ _ scratch), f.2⟩

theorem MachineFrame.pcs {s : Guest} {t : RAMMachine} (f : MachineFrame s t) (a : Address) :
    MachineFrame s (setPCs t a) :=
  ⟨frame_trans f.1 (frameSetPCs _ _ _), f.2⟩

theorem startReg {l s} (h : Loaded l s) (r : Register)
    (hr : r ∈ [.x2,.x5,.x6,.x10,.x11,.x12]) [Inhabited (RegisterType r)] :
    s.machine.regs.get? r = some (reg s.machine r) := by
  have hs := h.registers r hr
  cases e : s.machine.regs.get? r <;> simp [reg, e] at hs ⊢

theorem addOne (p : Address) (i : Nat) : address p i + 1#64 = address p (i+1) := by simp [address, atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem runZero (t : RAMMachine) (pc : Address) :
    (rX_bits (r 0)).run (put t .nextPC pc) = .ok 0#64 (put t .nextPC pc) := rfl

theorem runX5 {t : RAMMachine} {v : Address} (h : t.regs.get? .x5 = some v) (pc : Address) :
    (rX_bits (r 5)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x5 _ (inStage t _ _ _ (by decide) h)]

theorem readX5 {t : RAMMachine} {v : Address} (h : t.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run t = .ok v t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x5 _ h]

theorem runX6 {t : RAMMachine} {v : Address} (h : t.regs.get? .x6 = some v) (pc : Address) :
    (rX_bits (r 6)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x6 _ (inStage t _ _ _ (by decide) h)]

theorem readX6 {t : RAMMachine} {v : Address} (h : t.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run t = .ok v t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x6 _ h]

theorem runX10 {t : RAMMachine} {v : Address} (h : t.regs.get? .x10 = some v) (pc : Address) :
    (rX_bits (r 10)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x10 _ (inStage t _ _ _ (by decide) h)]

theorem readX10 {t : RAMMachine} {v : Address} (h : t.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run t = .ok v t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ h]

theorem runX11 {t : RAMMachine} {v : Address} (h : t.regs.get? .x11 = some v) (pc : Address) :
    (rX_bits (r 11)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x11 _ (inStage t _ _ _ (by decide) h)]

theorem readX11 {t : RAMMachine} {v : Address} (h : t.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run t = .ok v t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ h]

theorem runX12 {t : RAMMachine} {v : Address} (h : t.regs.get? .x12 = some v) (pc : Address) :
    (rX_bits (r 12)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x12 _ (inStage t _ _ _ (by decide) h)]

theorem readX12 {t : RAMMachine} {v : Address} (h : t.regs.get? .x12 = some v) :
    (rX_bits (r 12)).run t = .ok v t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]

inductive AddAt : Nat → BitVec 12 → BitVec 5 → BitVec 5 → Register → Prop
  | threshold : AddAt 4 154 0 6 .x6
  | payload : AddAt 280 122 12 12 .x12
  | limit : AddAt 284 32 11 6 .x6
  | source : AddAt 296 1 11 11 .x11
  | destination : AddAt 300 1 12 12 .x12
  | success : AddAt 308 0 0 10 .x10
  | short : AddAt 316 1 0 10 .x10

theorem stepAdd {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat} {imm : BitVec 12}
    {src dst : BitVec 5} {reg : Register} (site : AddAt i imm src dst reg)
    (convert : RegisterType reg = Address)
    (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (value : Address)
    (rx : (rX_bits (r src)).run (put t .nextPC (address l.actualEntry (i+4))) =
      .ok value (put t .nextPC (address l.actualEntry (i+4)))) :
    Executes [event l.actualEntry i] t
      (advance t reg (convert.symm ▸ (value + sign_extend (m := 64) imm)) (address l.actualEntry (i+4))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have member : i ∈ offsets := by cases site <;> decide
  have enc : inst i = .ITYPE (imm, r src, r dst, .ADDI) := by cases site <;> rfl
  unfold advance
  refine ordinaryStep h fr member pc enc ?_ ?_ ?_
  · simp only [observe, run_bind, readPC, run_pure]
    first | rfl | cases site <;> rfl
  · rw [nextAddress]
    cases site <;> simp only [execute, execute_ITYPE, run_bind, run_pure, rx] <;> rfl
  · exact (read_put_other _ _ _ _ (by cases site <;> decide)).trans (read_put _ _ _)

theorem jump (s : RAMMachine) (pc next : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc+sign_extend (m := 64) imm)) := by
  have edge := permit_jump s _ aligned compressed
  have zeroWrite (q : RAMMachine) : (wX_bits (r 0) next).run q = .ok () q := rfl
  simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ atPC,
    show (get_next_pc ()).run s = .ok next s from run_read _ .nextPC _ atNext, edge, zeroWrite]

theorem skipClient {l s} (h : Loaded l s) {t : RAMMachine}
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 160)) :
    Executes [event l.actualEntry 160] t (setPCs t (address l.actualEntry 192)) := by
  let n := address l.actualEntry 164
  let u := put t .nextPC n
  have fr : ProtectedFrame s.footprint s.machine u :=
    frame_trans f (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have dst : address l.actualEntry 160 + sign_extend (m := 64) (32 : BitVec 21) = address l.actualEntry 192 :=
    nextAddress _ 160 32
  have effect := jump u _ n 32 (inStage t n _ _ (by decide) pc) (read_put _ _ _)
    (by rw [dst]; exact alignedSite h 192 (by decide)) (zca_of_frame fr h.misa)
  rw [dst] at effect
  have seen : (observe (.JAL (32,r 0))).run t = .ok (event l.actualEntry 160) t := by
    have rp : (get_arch_pc ()).run t = .ok (address l.actualEntry 160) t := run_read _ _ _ pc
    simp only [observe,run_bind,rp,run_pure]
    rfl
  refine .next pc ?_ (.stop _)
  have ex := ordinaryStep h f (by decide) pc rfl seen
    (after := put u .nextPC (address l.actualEntry 192))
    (by rw [nextAddress]; exact effect) (read_put _ _ _)
  simpa only [u,setPCs,overwriteNext] using ex

inductive Seed : Nat → Address → Prop
  | at12 : Seed 12 0x18
  | at20 : Seed 20 0x82
  | at28 : Seed 28 0x10101000
  | at88 : Seed 88 0x162000
  | at132 : Seed 132 0x40e4d000
  | at164 : Seed 164 0x40e8e000
  | at196 : Seed 196 0xc6d000
  | at232 : Seed 232 0x3335000
  | at268 : Seed 268 0x79

theorem stepSeed {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat} {v : Address}
    (row : Seed i v) (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i)) :
    Executes [event l.actualEntry i] t (advance t .x5 v (address l.actualEntry (i+4))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have member : i ∈ offsets := by cases row <;> decide
  unfold advance
  refine ordinaryStep h fr member pc rfl ?_ ?_ ?_
  · cases row <;> simp only [inst,observe,run_bind,readPC,run_pure] <;> rfl
  · rw [nextAddress]
    have rx := runZero t (address l.actualEntry (i+4))
    cases row <;> simp only [inst,execute,execute_ITYPE,execute_UTYPE,execute_SHIFTIOP,
      run_bind,run_pure,rx] <;> rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

inductive Update : Nat → Address → Address → Prop
  | at32 : Update 32 0x10101000 0x101010000
  | at36 : Update 36 0x101010000 0x101010101
  | at40 : Update 40 0x101010101 0x1010101010000
  | at44 : Update 44 0x1010101010000 0x1010101010101
  | at48 : Update 48 0x1010101010101 0x2020202020202000
  | at52 : Update 52 0x2020202020202000 0x2020202020202020
  | at92 : Update 92 0x162000 0x161997
  | at96 : Update 96 0x161997 0x161997000
  | at100 : Update 100 0x161997000 0x161997189
  | at104 : Update 104 0x161997189 0x2c332e3120000
  | at108 : Update 108 0x2c332e3120000 0x2c332e3120535
  | at112 : Update 112 0x2c332e3120535 0x2c332e3120535000
  | at116 : Update 116 0x2c332e3120535000 0x2c332e3120534c54
  | at136 : Update 136 0x40e4d000 0x40e4caed
  | at140 : Update 140 0x40e4caed 0x103932bb4000
  | at144 : Update 144 0x103932bb4000 0x103932bb3933
  | at148 : Update 148 0x103932bb3933 0x103932bb3933000
  | at152 : Update 152 0x103932bb3933000 0x103932bb3932b99
  | at156 : Update 156 0x103932bb3932b99 0x2072657672657320
  | at168 : Update 168 0x40e8e000 0x40e8dccb
  | at172 : Update 172 0x40e8dccb 0x81d1b996000
  | at176 : Update 176 0x81d1b996000 0x81d1b995a5b
  | at180 : Update 180 0x81d1b995a5b 0x103a3732b4b6000
  | at184 : Update 184 0x103a3732b4b6000 0x103a3732b4b6319
  | at188 : Update 188 0x103a3732b4b6319 0x20746e65696c6320
  | at200 : Update 200 0xc6d000 0xc6d2cd
  | at204 : Update 204 0xc6d2cd 0x18da59a000
  | at208 : Update 208 0x18da59a000 0x18da599a5d
  | at212 : Update 212 0x18da599a5d 0x31b4b334ba000
  | at216 : Update 216 0x31b4b334ba000 0x31b4b334ba393
  | at220 : Update 220 0x31b4b334ba393 0x6369666974726000
  | at224 : Update 224 0x6369666974726000 0x6369666974726543
  | at236 : Update 236 0x3335000 0x3334b93
  | at240 : Update 240 0x3334b93 0x3334b93000
  | at244 : Update 244 0x3334b93000 0x3334b932ab
  | at248 : Update 248 0x3334b932ab 0x6669726556000
  | at252 : Update 252 0x6669726556000 0x6669726556657
  | at256 : Update 256 0x6669726556657 0x6669726556657000
  | at260 : Update 260 0x6669726556657000 0x6669726556657461

theorem stepUpdate {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat} {old v : Address}
    (row : Update i old v) (fr : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry i)) (src : t.regs.get? .x5 = some old) :
    Executes [event l.actualEntry i] t (advance t .x5 v (address l.actualEntry (i+4))) := by
  refine .next pc ?_ (.stop _)
  have readPC : (get_arch_pc ()).run t = .ok (address l.actualEntry i) t := run_read _ _ _ pc
  have member : i ∈ offsets := by cases row <;> decide
  unfold advance
  refine ordinaryStep h fr member pc rfl ?_ ?_ ?_
  · cases row <;> simp only [inst,observe,run_bind,readPC,run_pure] <;> rfl
  · rw [nextAddress]
    have rx := runX5 src (address l.actualEntry (i+4))
    cases row <;> simp only [inst,execute,execute_ITYPE,execute_UTYPE,execute_SHIFTIOP,
      run_bind,run_pure,rx] <;> rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.CvPut.RISCV64
