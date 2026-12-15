import Proofs.QuicStreamAckedRISCV64Control
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem one_and {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .AND)) :
    let t := regStep load.actualEntry off s dst (x &&& y)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off lhs _ leftKnown left
  have r2 := stage_reads load.actualEntry off rhs _ rightKnown right
  simp only [execute_RTYPE, run_bind, r1, r2, run_pure]
  erw [xregWrite _ dst writes _]
  rfl

theorem one_or {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst)
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .OR)) :
    let t := regStep load.actualEntry off s dst (x ||| y)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off lhs _ leftKnown left
  have r2 := stage_reads load.actualEntry off rhs _ rightKnown right
  simp only [execute_RTYPE, run_bind, r1, r2, run_pure]
  erw [xregWrite _ dst writes _]
  rfl

theorem one_ori {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ORI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_ITYPE,run_bind,r1,run_pure]
  erw [xregWrite _ dst writes _]
  rfl

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [xregWrite _ dst writes]
  rfl

theorem ram_scope (e : Loaded l a) {d : Nat} (fit : d+8 ≤ 352) (align : d%8 = 0) :
    let p := buffers a
    let v := streamPtr a + BitVec.ofNat 64 d
    canRead p v 8 ∧ canWrite p v 8 ∧ v.toNat + 8 ≤ 2^64 := by
  have bound : (input a).stream + d + 8 ≤ (buffers a).extent := by have := slot_fit a; omega
  have aligned : (input a).stream % 8 = 0 := a.input.queue.slot.aligned
  have both := stateScope e.geometry bound (by omega)
  dsimp only
  rw [streamAddr]
  exact ⟨both.1,both.2,(stateFit e.geometry bound).2.2⟩

end Quic.StreamAcked.RISCV64
