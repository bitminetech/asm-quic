import Proofs.QuicCertAlgRISCV64Read
import Proofs.QuicRefAckedRISCV64Locate
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem tag_byte (e : Loaded l a)
    (m : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)) :
    bytes a s (frameRef a).toNat = tag a := by
  rw [ref_nat e]
  have fit := ref_fit a
  exact m.state e.geometry _ (by omega)

open Sail.ConcurrencyInterfaceV1.PreSail

theorem load_u1 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : Known rd)
    (scope : canRead (buffers a) (pointer+sign_extend (m := 64) imm) 1)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 1 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 1).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 1).setWidth 64))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.loads s frame _ 1 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 1 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame
  have user := (entry.live s frame).1
  have access := registerWidth1Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]
  rfl

theorem one_load_u1 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), true, 1))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 1) :
    let next := regStep load.actualEntry off s dst
      ((mappedBytes (mapping a s) dest 1).setWidth 64)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s next ∧
      At (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  subst dest
  exact load_u1 entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

theorem load_u2 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : Known rd)
    (scope : canRead (buffers a) (pointer+sign_extend (m := 64) imm) 2)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 2 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 2).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 2).setWidth 64))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.loads s frame _ 2 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 2 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame
  have user := (entry.live s frame).1
  have access := Quic.CertAlg.RISCV64.registerWidth2Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (2 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]
  rfl

theorem one_load_u2 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), true, 2))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 2) :
    let next := regStep load.actualEntry off s dst
      ((mappedBytes (mapping a s) dest 2).setWidth 64)
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s next ∧
      At (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site writes
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  subst dest
  exact load_u2 entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

end Quic.RefAcked.RISCV64
