import Proofs.QuicTPWriteRISCV64Ops

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

theorem atMove0 (k : Fin 8) (b : Address) (s : RAMMachine) :
    observe (address b (moveBase k + 0)) (moveBase k + 0) s =
      ⟨address b (moveBase k + 0),fetchWidth (address b (moveBase k + 0)) (moveBase k + 0),[]⟩ := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite0 (k : Fin 8) :
    (moveBase k + 0) ∈ rvSites ∧ instructionWidth (moveBase k + 0) = 2 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc0 (k : Fin 8) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (moveBase k + 0))) = .BTYPE (18,r 0,r 12,.BEQ) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo0 (k : Fin 8) (b : Address) :
    address b (moveBase k + 0) + sign_extend (m := 64) (18 : BitVec 13) =
      address b (moveBase k + 18) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven0 (k : Fin 8) : (moveBase k + 18) % 2 = 0 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem atMove2 (k : Fin 8) (b : Address) (s : RAMMachine) :
    observe (address b (moveBase k + 2)) (moveBase k + 2) s =
      ⟨address b (moveBase k + 2),fetchWidth (address b (moveBase k + 2)) (moveBase k + 2),[(.read,reg s .x11,1)]⟩ := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite2 (k : Fin 8) :
    (moveBase k + 2) ∈ rvSites ∧ instructionWidth (moveBase k + 2) = 4 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc2 (k : Fin 8) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (moveBase k + 2))) = .LOAD (0,r 11,r 13,true,1) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove6 (k : Fin 8) (b : Address) (s : RAMMachine) :
    observe (address b (moveBase k + 6)) (moveBase k + 6) s =
      ⟨address b (moveBase k + 6),fetchWidth (address b (moveBase k + 6)) (moveBase k + 6),[(.write,reg s .x10,1)]⟩ := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite6 (k : Fin 8) :
    (moveBase k + 6) ∈ rvSites ∧ instructionWidth (moveBase k + 6) = 4 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc6 (k : Fin 8) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (moveBase k + 6))) = .STORE (0,r 13,r 10,1) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove10 (k : Fin 8) (b : Address) (s : RAMMachine) :
    observe (address b (moveBase k + 10)) (moveBase k + 10) s =
      ⟨address b (moveBase k + 10),fetchWidth (address b (moveBase k + 10)) (moveBase k + 10),[]⟩ := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite10 (k : Fin 8) :
    (moveBase k + 10) ∈ rvSites ∧ instructionWidth (moveBase k + 10) = 2 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc10 (k : Fin 8) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (moveBase k + 10))) = .ITYPE (1,r 11,r 11,.ADDI) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove12 (k : Fin 8) (b : Address) (s : RAMMachine) :
    observe (address b (moveBase k + 12)) (moveBase k + 12) s =
      ⟨address b (moveBase k + 12),fetchWidth (address b (moveBase k + 12)) (moveBase k + 12),[]⟩ := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite12 (k : Fin 8) :
    (moveBase k + 12) ∈ rvSites ∧ instructionWidth (moveBase k + 12) = 2 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc12 (k : Fin 8) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (moveBase k + 12))) = .ITYPE (1,r 10,r 10,.ADDI) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove14 (k : Fin 8) (b : Address) (s : RAMMachine) :
    observe (address b (moveBase k + 14)) (moveBase k + 14) s =
      ⟨address b (moveBase k + 14),fetchWidth (address b (moveBase k + 14)) (moveBase k + 14),[]⟩ := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite14 (k : Fin 8) :
    (moveBase k + 14) ∈ rvSites ∧ instructionWidth (moveBase k + 14) = 2 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc14 (k : Fin 8) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (moveBase k + 14))) = .ITYPE (-1,r 12,r 12,.ADDI) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atMove16 (k : Fin 8) (b : Address) (s : RAMMachine) :
    observe (address b (moveBase k + 16)) (moveBase k + 16) s =
      ⟨address b (moveBase k + 16),fetchWidth (address b (moveBase k + 16)) (moveBase k + 16),[]⟩ := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveSite16 (k : Fin 8) :
    (moveBase k + 16) ∈ rvSites ∧ instructionWidth (moveBase k + 16) = 2 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem moveEnc16 (k : Fin 8) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (moveBase k + 16))) = .BTYPE (-14,r 0,r 12,.BNE) := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem moveTo16 (k : Fin 8) (b : Address) :
    address b (moveBase k + 16) + sign_extend (m := 64) (-14 : BitVec 13) =
      address b (moveBase k + 2) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem moveEven16 (k : Fin 8) : (moveBase k + 2) % 2 = 0 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Quic.TPWrite.RISCV64
