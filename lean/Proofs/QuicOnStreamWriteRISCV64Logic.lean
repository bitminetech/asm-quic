import Proofs.QuicOnStreamWriteRISCV64Offset

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem one_and {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .AND)) :
    let t := regStep load.actualEntry off s dst (x &&& y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off lhs _ leftKnown left
  have r2 := stage_reads load.actualEntry off rhs _ rightKnown right
  simp only [execute_RTYPE, run_bind, r1, r2, run_pure]
  erw [xregWrite _ dst writes _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x-y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off lhs _ leftKnown left
  have r2 := stage_reads load.actualEntry off rhs _ rightKnown right
  simp only [execute_RTYPE, run_bind, r1, r2, run_pure]
  erw [xregWrite _ dst writes _]
  rfl

theorem one_srli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [xregWrite _ dst writes]
  rfl

theorem load_mask_hi (e : Loaded load a) (h : At (a := a) load s 50) :
    let t := regStep load.actualEntry 50 s 31 4096
    Runs a [observe (address load.actualEntry 50) 50 s] s t ∧
      At (a := a) load t 52 := by
  apply one_reg e h (by decide) (validReg 31 (by decide)) 4096
    (.inl (by simp [xreg,duringCall,volatileReg]))
  change (execute_UTYPE 1 (r 31) .LUI).run (stage load.actualEntry 50 s) = _
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

end Quic.OnStreamWrite.RISCV64
