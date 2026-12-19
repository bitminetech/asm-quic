import Proofs.QuicHeapAllocRISCV64Ops

noncomputable section
namespace Quic.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers} {m : Bytes}

def Hold (l : Load .linuxRV) (a : Invocation) (phase : Phase) (m : Bytes) (s : RAMMachine) : Prop :=
  let p := buffers l.actualEntry a
  match phase with
  | .entry => a.initial = s ∧ bytes a a.initial = m
  | .sizing n top k =>
      At (a := a) l s 28 ∧ bytes a s = m ∧
      HasWord s 13 (BitVec.ofNat 64 (blockBytes top)) ∧
      HasWord s 11 (BitVec.ofNat 64 (n+16)) ∧
      HasWord s 14 (BitVec.ofNat 64 (k)) ∧
      HasWord s 15 (BitVec.ofNat 64 (blockBytes k)) ∧
      HasWord s 10 (p.state) ∧
      HasWord s 12 (p.payload)
  | .scan top want k =>
      At (a := a) l s 56 ∧ bytes a s = m ∧
      HasWord s 13 (BitVec.ofNat 64 (blockBytes top)) ∧
      HasWord s 16 (BitVec.ofNat 64 (want)) ∧
      HasWord s 14 (BitVec.ofNat 64 (k)) ∧
      HasWord s 15 (BitVec.ofNat 64 (blockBytes k)) ∧
      HasWord s 17 (p.state+968) ∧
      HasWord s 5 (BitVec.ofNat 64 (noBlock)) ∧
      HasWord s 10 (p.state) ∧
      HasWord s 12 (p.payload)
  | .splitting start offset want k =>
      At (a := a) l s 128 ∧ bytes a s = m ∧
      HasWord s 13 (p.state + BitVec.ofNat 64 (start)) ∧
      HasWord s 11 (p.state + BitVec.ofNat 64 (start+offset)) ∧
      HasWord s 16 (BitVec.ofNat 64 (want)) ∧
      HasWord s 14 (BitVec.ofNat 64 (k)) ∧
      HasWord s 15 (BitVec.ofNat 64 (blockBytes k)) ∧
      HasWord s 17 (p.state+968) ∧
      HasWord s 5 (BitVec.ofNat 64 (noBlock)) ∧
      HasWord s 10 (p.state) ∧
      HasWord s 12 (p.payload)
  | .empty =>
      At (a := a) l s 216 ∧ bytes a s = m ∧
      HasWord s 10 (p.state) ∧
      HasWord s 12 (p.payload)
  | .publish v =>
      At (a := a) l s 220 ∧ bytes a s = m ∧
      HasWord s 11 (BitVec.ofNat 64 (v)) ∧
      HasWord s 10 (p.state) ∧
      HasWord s 12 (p.payload)

  | .returned => s.regs.get? .PC = some (returnPC l) ∧ HasWord s 10 0 ∧
      ResidentFrame a.footprint a.initial s ∧ KeepsRegs a.initial s ∧ bytes a s = m

def Goes (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (z : Segment) (phase : Phase) (m : Bytes) :=
  ∃ t, Steps l.actualEntry (rvTrace (buffers l.actualEntry a) z) s t ∧ Hold l a phase m t

theorem branchTarget (base : Address) (off dest : Nat) (delta : Address)
    (eq : BitVec.ofNat 64 off + delta = BitVec.ofNat 64 dest) :
    address base off + delta = address base dest := by
  rw [address,address,BitVec.add_assoc,eq]

theorem shlThree (k : Nat) :
    (BitVec.ofNat 64 k <<< (3 : Nat)) = BitVec.ofNat 64 k * 8 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem slotAddr (p : Buffers) (k : Nat) :
    p.state+968+BitVec.ofNat 64 k*8 = p.state+BitVec.ofNat 64 (headField k) := by
  rw [← head_address,BitVec.add_assoc,BitVec.add_comm (968 : Address),← BitVec.add_assoc]

theorem smallEq {i j : Nat} (x : i < 2^64) (y : j < 2^64) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] at e
  · intro e; rw [e]

end Quic.HeapAlloc.RISCV64
