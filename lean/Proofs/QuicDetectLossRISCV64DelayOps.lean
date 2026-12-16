import Proofs.QuicDetectLossRISCV64Maximum
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [xregWrite _ dst writes]
  rfl

theorem one_srli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [xregWrite _ dst writes]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf execute
  rw [encoding]
  simp only [run_bind,run_pure,execute_ITYPE,stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  rfl


theorem one_sub {off lhs rhs dst : Nat} (e : Loaded l a)
    (h : At (a := a) l s off) (site : off ∈ rvSites)
    (lk : ReadableReg lhs) (rk : ReadableReg rhs) (wr : WritesReg dst)
    (x y : Address) (lval : HasWord s lhs x) (rval : HasWord s rhs y)
    (op : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .RTYPE (r (BitVec.ofNat 5 rhs),r (BitVec.ofNat 5 lhs),r (BitVec.ofNat 5 dst),.SUB)) :
    let t := regStep l.actualEntry off s dst (x-y)
    Steps l.actualEntry [observe (address l.actualEntry off) off s] s t ∧
      At (a := a) l t (off + instructionWidth off) := by
  apply one_reg e h site wr
  unfold executeLeaf execute
  rw [op]
  simp only [execute_RTYPE,run_bind,stage_reads _ _ _ _ lk lval,
    stage_reads _ _ _ _ rk rval,run_pure]
  erw [xregWrite _ _ wr];rfl


structure Scaled (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends ClockState a s off where
  amount : HasWord s 20 (scaledW a.input.x)

structure DelayReady (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends ClockState a s off where
  delay : HasWord s 20 (delayW a.input.x)

end Quic.DetectLoss.Machine.RISCV64
