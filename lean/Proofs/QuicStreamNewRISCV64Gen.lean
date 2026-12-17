import Proofs.QuicStreamNewRISCV64Lookup
import Proofs.QuicStreamNewPartial

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

open Sail.ConcurrencyInterfaceV1.PreSail

theorem load_u32 {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (entry : Loaded load a) (frame : CallFrame a s)
    (imm : BitVec 12) (rs : regidx) (rd : Nat) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (known : ValidReg rd)
    (scope : canRead (buffers a) (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0) :
    (execute_LOAD imm rs (r (BitVec.ofNat 5 rd)) true 4).run s =
      .ok (.Retire_Success ()) (put s (xreg rd)
        (word rd ((mappedBytes (mapping a s) (pointer+sign_extend (m := 64) imm) 4).zeroExtend 64))) := by
  obtain ⟨translate, data, unmasked, _⟩ := entry.loads s frame _ 4 scope
  have ram : OrdinaryRead (mapping a s) s (pointer+sign_extend (m := 64) imm) 4 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.translation s frame
  have user := (entry.live s frame).1
  have access := registerWidth4Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : BitVec 32, extend_value true v = v.zeroExtend 64 from fun _ => rfl]
  simp only [run_bind, xregWrite _ rd known, run_pure, RETIRE_SUCCESS]

theorem one_load4 {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .LOAD (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), true, 4))
    (dest : Address) (eq : v + sign_extend (m := 64) imm = dest)
    (scope : canRead (buffers a) dest 4)
    (allow : duringCall (xreg dst) ∨ a.initial.regs.get? (xreg dst) =
      some (word dst ((mappedBytes (mapping a s) dest 4).zeroExtend 64))) :
    let next := regStep load.actualEntry off s dst
      ((mappedBytes (mapping a s) dest 4).zeroExtend 64)
    Runs a [observe (address load.actualEntry off) off s] s next ∧
      At (a := a) load next (off + instructionWidth off) := by
  apply one_reg entry h site writes _ allow
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  have f := CallFrame.trans h.frame (stage_frame a load.actualEntry off s)
  subst dest
  exact load_u32 entry f imm _ dst v (stage_reads _ _ _ _ known has) writes scope scope.2.1

theorem ori64 (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ORI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v ||| sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_ori {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ORI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v ||| sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (.inl allow)
  unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
  rw [encoding]
  exact ori64 _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem Control.read4 {d : Nat} {m : Bytes} (c : Control a m s) (e : Loaded load a)
    (fit : d + 4 ≤ (buffers a).extent) :
    (mappedBytes (mapping a s) (ptr (buffers a) d) 4).zeroExtend 64 =
      BitVec.ofNat 64 (readLE m d 4) := by
  have ok : (ptr (buffers a) d).toNat + 4 ≤ 2^64 := subvalid e.geometry.stateValid (e.geometry.state fit (by decide))
  rw [← c.view.readN e.geometry fit (by decide)]
  rw [← mapped_readLE a s _ _ ok,BitVec.ofNat_toNat]

end Quic.StreamNew.RISCV64
