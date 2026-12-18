import Proofs.QuicDerTimeRISCV64Loop

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Live (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some (address a.b.entry off)
  frame : Framed a s
  stack : HasWord s 2 (frameBase a.b)
  bank : Bank a (bytes a s)
  out : HasWord s 22 a.b.output

structure Header (a : Invocation) (s : RAMMachine) : Prop where
  active : Live a s 50
  pos : HasWord s 9 a.b.cursor
  tag : HasWord s 21 (BitVec.ofNat 64 a.input.tag.toNat)
  len : HasWord s 6 (BitVec.ofNat 64 a.input.content.length)

open Quic.HeapAlloc.Registered (inside_offset offset_nat)

theorem headerCell (e : Loaded load a) (i : Nat) (h : i < 3) :
    inside a.b.input (a.b.tlv + BitVec.ofNat 64 (i*8)) 8 ∧
    (a.b.tlv + BitVec.ofNat 64 (i*8)).toNat % 8 = 0 := by
  have fit : i*8 + 8 ≤ a.b.input.size := by change _ ≤ 24; omega
  constructor
  · exact inside_offset e.geometry.event fit (by decide)
  · have eq : (a.b.tlv + BitVec.ofNat 64 (i*8)).toNat = a.b.tlv.toNat + i*8 :=
      offset_nat e.geometry.event fit (by decide)
    rw [eq]
    have := e.geometry.tlvAlign
    omega

theorem tlvCells (e : Loaded load a) :
    inside a.b.input a.b.tlv 8 ∧ inside a.b.input (a.b.tlv+8) 8 ∧
    inside a.b.input (a.b.tlv+16) 8 := by
  have z : inside a.b.input (a.b.tlv+0#64) 8 := (headerCell e 0 (by decide)).1
  rw [BitVec.add_zero] at z
  exact ⟨z,(headerCell e 1 (by decide)).1,(headerCell e 2 (by decide)).1⟩

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x-y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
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
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)


end Quic.DerTime.RISCV64
