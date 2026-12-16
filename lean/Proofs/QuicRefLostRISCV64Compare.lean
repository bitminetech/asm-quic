import Proofs.QuicRefLostRISCV64Tag
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



structure Testing (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends Gate a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  value : HasWord s 5 ((tag a).toBitVec.setWidth 64)

theorem compare2 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 2 =
      decide (v = 2) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare1 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .ne (v.toBitVec.setWidth 64) 1 =
      decide (v ≠ 1) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare3 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 3 =
      decide (v = 3) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare5 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 5 =
      decide (v = 5) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare6 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 6 =
      decide (v = 6) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare9 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .ne (v.toBitVec.setWidth 64) 9 =
      decide (v ≠ 9) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare4 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 4 =
      decide (v = 4) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare7 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 7 =
      decide (v = 7) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare8 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .ne (v.toBitVec.setWidth 64) 8 =
      decide (v ≠ 8) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem Gate.set6 {b : Address} {off : Nat} {val : Address} (h : Gate a s)
    (f : CallFrame a (regStep b off s 6 val)) : Gate a (regStep b off s 6 val) :=
  ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),f,h.saved,h.writes⟩,
    regStep_keeps h.state (by decide) (by decide) (by decide),
    regStep_keeps h.arg (by decide) (by decide) (by decide),
    regStep_keeps h.base (by decide) (by decide) (by decide),
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),
    h.scratch.regStep,regStep_keeps h.connPtr (by decide) (by decide) (by decide),h.stack⟩

theorem Gate.set7 {b : Address} {off : Nat} {val : Address} (h : Gate a s)
    (f : CallFrame a (regStep b off s 7 val)) : Gate a (regStep b off s 7 val) :=
  ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),f,h.saved,h.writes⟩,
    regStep_keeps h.state (by decide) (by decide) (by decide),
    regStep_keeps h.arg (by decide) (by decide) (by decide),
    regStep_keeps h.base (by decide) (by decide) (by decide),
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),
    h.scratch.regStep,regStep_keeps h.connPtr (by decide) (by decide) (by decide),h.stack⟩

theorem Gate.set28 {b : Address} {off : Nat} {val : Address} (h : Gate a s)
    (f : CallFrame a (regStep b off s 28 val)) : Gate a (regStep b off s 28 val) :=
  ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),f,h.saved,h.writes⟩,
    regStep_keeps h.state (by decide) (by decide) (by decide),
    regStep_keeps h.arg (by decide) (by decide) (by decide),
    regStep_keeps h.base (by decide) (by decide) (by decide),
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),
    h.scratch.regStep,regStep_keeps h.connPtr (by decide) (by decide) (by decide),h.stack⟩

theorem Gate.set19 {b : Address} {off : Nat} {val : Address} (h : Gate a s)
    (f : CallFrame a (regStep b off s 19 val)) : Gate a (regStep b off s 19 val) :=
  ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),f,h.saved,h.writes⟩,
    regStep_keeps h.state (by decide) (by decide) (by decide),
    regStep_keeps h.arg (by decide) (by decide) (by decide),
    regStep_keeps h.base (by decide) (by decide) (by decide),
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),
    h.scratch.regStep,regStep_keeps h.connPtr (by decide) (by decide) (by decide),h.stack⟩

theorem Gate.taken {b : Address} {off : Nat} {dest : Address} (h : Gate a s)
    (f : CallFrame a (jumpStep b off s dest)) : Gate a (jumpStep b off s dest) :=
  ⟨⟨jump_keeps h.sp (by decide) (by decide),f,h.saved,h.writes⟩,
    jump_keeps h.state (by decide) (by decide),
    jump_keeps h.arg (by decide) (by decide),
    jump_keeps h.base (by decide) (by decide),
    jump_keeps h.refPtr (by decide) (by decide),
    h.scratch.jumpStep,jump_keeps h.connPtr (by decide) (by decide),h.stack⟩

theorem Gate.next {b : Address} {off : Nat} (h : Gate a s)
    (f : CallFrame a (skipStep b off s)) : Gate a (skipStep b off s) :=
  ⟨⟨skip_keeps h.sp (by decide) (by decide),f,h.saved,h.writes⟩,
    skip_keeps h.state (by decide) (by decide),
    skip_keeps h.arg (by decide) (by decide),
    skip_keeps h.base (by decide) (by decide),
    skip_keeps h.refPtr (by decide) (by decide),
    h.scratch.skipStep,skip_keeps h.connPtr (by decide) (by decide),h.stack⟩

end Quic.RefLost.RISCV64
