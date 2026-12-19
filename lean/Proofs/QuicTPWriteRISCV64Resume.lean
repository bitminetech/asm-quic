import Proofs.QuicTPWriteReload
import Proofs.QuicTPWriteRISCV64CopyRun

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
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

def resumeOffset (k : Fin 6) : Nat := ([58, 110, 160, 210, 260, 310] : List Nat)[k.val]

theorem resumeCopy (k : Fin 6) : resumeOffset k + 10 = moveBase (integerIndex k) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atResume0 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (resumeOffset k + 0)) (resumeOffset k + 0) s =
      ⟨address b (resumeOffset k + 0),fetchWidth (address b (resumeOffset k + 0)) (resumeOffset k + 0),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem resumeSite0 (k : Fin 6) :
    (resumeOffset k + 0) ∈ rvSites ∧ instructionWidth (resumeOffset k + 0) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem resumeEnc0 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (resumeOffset k + 0))) = .BTYPE (4,r 0,r 10,.BEQ) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem resumeTo0 (k : Fin 6) (b : Address) :
    address b (resumeOffset k + 0) + sign_extend (m := 64) (4 : BitVec 13) =
      address b (resumeOffset k + 4) := by
  simp only [address,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem resumeEven0 (k : Fin 6) : (resumeOffset k + 4) % 2 = 0 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem atResume4 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (resumeOffset k + 4)) (resumeOffset k + 4) s =
      ⟨address b (resumeOffset k + 4),fetchWidth (address b (resumeOffset k + 4)) (resumeOffset k + 4),[(.read,reg s .x2 + 136,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem resumeSite4 (k : Fin 6) :
    (resumeOffset k + 4) ∈ rvSites ∧ instructionWidth (resumeOffset k + 4) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem resumeEnc4 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (resumeOffset k + 4))) = .LOAD (136,r 2,r 10,false,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atResume6 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (resumeOffset k + 6)) (resumeOffset k + 6) s =
      ⟨address b (resumeOffset k + 6),fetchWidth (address b (resumeOffset k + 6)) (resumeOffset k + 6),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem resumeSite6 (k : Fin 6) :
    (resumeOffset k + 6) ∈ rvSites ∧ instructionWidth (resumeOffset k + 6) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem resumeEnc6 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (resumeOffset k + 6))) = .ITYPE (152,r 2,r 11,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atResume8 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (resumeOffset k + 8)) (resumeOffset k + 8) s =
      ⟨address b (resumeOffset k + 8),fetchWidth (address b (resumeOffset k + 8)) (resumeOffset k + 8),[(.read,reg s .x2 + 144,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem resumeSite8 (k : Fin 6) :
    (resumeOffset k + 8) ∈ rvSites ∧ instructionWidth (resumeOffset k + 8) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem resumeEnc8 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (resumeOffset k + 8))) = .LOAD (144,r 2,r 12,false,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPWrite.RISCV64
