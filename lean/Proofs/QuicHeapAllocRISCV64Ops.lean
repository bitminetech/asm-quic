import Proofs.QuicHeapAllocRISCV64Control
import Proofs.QuicHeapAllocRISCV64Entry
import Proofs.QuicHeapAllocRISCV64Bytes
import Proofs.QuicHeapAllocArithmetic
import Proofs.QuicHeapAllocSimulation

noncomputable section
namespace Quic.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers} {m : Bytes}
theorem one_srli {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : instructionAt off = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SRLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v >>> imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v >>> imm.toNat)) (off+4) := by
  apply one_reg entry h site writes
  rw [encoding]
  unfold executeLeaf
  simp only [run_bind, run_pure, execute_SHIFTIOP, stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  have extract : Sail.BitVec.extractLsb imm ((Int.ofNat Functions.log2_xlen)-1).toNat 0 = imm := by
    change imm.extractLsb' 0 6 = imm
    exact BitVec.extractLsb'_eq_self
  erw [extract]
  rfl

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ sites)
    (known : ReadableReg src) (writes : WritesReg dst) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : instructionAt off = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Steps load.actualEntry [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off+4) := by
  apply one_reg entry h site writes
  rw [encoding]
  unfold executeLeaf
  simp only [run_bind, run_pure, execute_SHIFTIOP, stage_reads _ _ _ _ known has]
  erw [xregWrite _ dst writes]
  have extract : Sail.BitVec.extractLsb imm ((Int.ofNat Functions.log2_xlen)-1).toNat 0 = imm := by
    change imm.extractLsb' 0 6 = imm
    exact BitVec.extractLsb'_eq_self
  erw [extract]
  rfl


theorem mappedWord (e : LoadedEntry l a) {d : Nat} (fit : d+8 ≤ a.extent)
    (mem : bytes a s = m) :
    let p := buffers l.actualEntry a
    mappedBytes (mapping a s) (p.state + BitVec.ofNat 64 d) 8 = BitVec.ofNat 64 (packed p m d) := by
  dsimp only
  rw [← mem]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readBound _ _ _)]
  exact (state_read_nat e s d 8 fit (by decide)).symm

theorem grantStore (e : LoadedEntry l a) {d w : Nat} (width : w = 4 ∨ w = 8)
    (align : d % w = 0) (fit : d+w ≤ a.extent) :
    let p := buffers l.actualEntry a
    siteWrite p (p.state + BitVec.ofNat 64 d) w ∧ (p.state + BitVec.ofNat 64 d).toNat % w = 0 := by
  let p := buffers l.actualEntry a
  have valid := e.leases.valid p.stateRegion (by simp [p])
  have positive : 0 < w := by omega
  have aligned := e.leases.aligned p.state (by simp [p])
  have pos : (p.state + BitVec.ofNat 64 d).toNat = p.state.toNat + d :=
    offset_nat valid fit positive
  have div : (p.state + BitVec.ofNat 64 d).toNat % w = 0 := by
    rw [pos]
    rcases width with rfl | rfl <;> omega
  exact ⟨⟨by rcases width with rfl | rfl; exact Or.inl ⟨rfl,div⟩; exact Or.inr ⟨rfl,div⟩,
    Or.inl (stateFits e.leases fit positive)⟩,div⟩

theorem storeWord (e : LoadedEntry l a) (s : RAMMachine) (v : Address) (w n : Nat)
    (width : w = 4 ∨ w = 8) (scope : siteWrite (buffers l.actualEntry a) v w) :
    bytes a (patch s (a.physical v) w ((BitVec.ofNat 64 n).setWidth (8*w))) =
      (Write.mk v.toNat w n).apply (bytes a s) := by
  rw [store_bytes e s v w (by omega) _ scope,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  have div : 2^(8*w) ∣ 2^64 := by rcases width with rfl | rfl <;> decide
  rw [Nat.mod_mod_of_dvd _ div,lowWrite _ _ _ width]

theorem writeMemory (e : LoadedEntry l a) {d w off : Nat} (n : Nat)
    (width : w = 4 ∨ w = 8) (fit : d+w ≤ a.extent)
    (scope : siteWrite (buffers l.actualEntry a)
      ((buffers l.actualEntry a).state + BitVec.ofNat 64 d) w)
    (mem : bytes a s = m) :
    let p := buffers l.actualEntry a
    let v := p.state + BitVec.ofNat 64 d
    bytes a (storeStep l.actualEntry off s (a.physical v) w ((BitVec.ofNat 64 n).setWidth (8*w))) =
      (relocate p ⟨d,w,n⟩).apply m := by
  dsimp only
  let p := buffers l.actualEntry a
  have pos : (p.state + BitVec.ofNat 64 d).toNat = p.state.toNat + d :=
    offset_nat (e.leases.valid p.stateRegion (by simp [p])) fit (by omega)
  have st := storeWord e (stage l.actualEntry off s) _ w n width scope
  have keep : bytes a (stage l.actualEntry off s) = m := (bytes_mem_congr (s := stage l.actualEntry off s)
    (t := s) rfl).trans mem
  rw [pos,keep] at st
  exact st

end Quic.HeapAlloc.RISCV64
