import Proofs.QuicPacketBuildRISCV64Byte

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : VarField}


variable {i off : Nat}

theorem orReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .OR).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x ||| y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_or {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .OR)) :
    let t := regStep load.actualEntry off s dst (x ||| y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact orReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


theorem HasWord.skip {k off : Nat} {base v : Address}  (h : HasWord s k v) :
    HasWord (skipStep base off s) k v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

open Quic.StreamFrame.Registered (ByteWrite)

theorem moveMem (a : Invocation) (s : RAMMachine) (base : Address) (off rd : Nat) (value : Address) :
    bytes a (regStep base off s rd value) = bytes a s := rfl

theorem reg10 {x : Address} (h : HasWord s 10 x) : reg s .x10 = x := by
  change s.regs.get? .x10 = some x at h
  simp [reg,h]

def Steady (s t : RAMMachine) : Prop :=
  ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

theorem Steady.refl (s : RAMMachine) : Steady s s := fun _ _ => rfl

theorem Steady.sp (h : Steady s t) {x : Address} (sp : HasWord s 2 x) : HasWord t 2 x :=
  (h .x2 (by simp [ScratchRegister])).trans sp

theorem Steady.move {pos dst : Nat} {d b : Address} (h : Steady s t)
    (yes : ScratchRegister (xreg dst)) : Steady s (regStep b pos t dst d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  have ne : j ≠ xreg dst := by rintro rfl;exact hj (.inl yes)
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Steady.skip {pos : Nat} {b : Address} (h : Steady s t) : Steady s (skipStep b pos t) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  unfold skipStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Steady.jump {pos : Nat} {d b : Address} (h : Steady s t) : Steady s (jumpStep b pos t d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  unfold jumpStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Steady.store {pos n : Nat} {ptr b : Address} {d : BitVec (8*n)}
    (h : Steady s t) : Steady s (storeStep b pos t ptr n d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx]
  exact h j hj

theorem skipMem (a : Invocation) (s : RAMMachine) (base : Address) (off : Nat) :
    bytes a (skipStep base off s) = bytes a s := rfl

theorem jumpMem (a : Invocation) (s : RAMMachine) (base : Address) (off : Nat) (d : Address) :
    bytes a (jumpStep base off s d) = bytes a s := rfl

theorem readByte (a : Invocation) (s : RAMMachine) (v : Address) :
    mappedBytes (mapping a s) v 1 = (bytes a s v.toNat).toBitVec := by
  simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

theorem byteStore (e : Loaded l a) (s : RAMMachine) (off : Nat)
    {dst : Address} (ok : canWrite a.b dst 1) (x : UInt8) :
    ByteWrite (bytes a s) (bytes a (storeStep l.actualEntry off s (a.physical dst) 1 x.toBitVec))
      dst x := by
  have eq : bytes a (storeStep l.actualEntry off s (a.physical dst) 1 x.toBitVec) =
      bytes a (patch s (a.physical dst) 1 x.toBitVec) := bytes_mem_congr (by rfl)
  rw [eq]
  exact byteWrite e _ ok _

end Quic.PacketBuild.RISCV64
