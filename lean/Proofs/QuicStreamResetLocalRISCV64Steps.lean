import Proofs.QuicStreamResetLocalRISCV64Fetch
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.StreamResetLocal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem steps_append {base : Address} {s u t : RAMMachine} {xs ys : List Event}
    (x : Steps base xs s u) (y : Steps base ys u t) : Steps base (xs ++ ys) s t := by
  induction x with
  | stop => exact y
  | wrapper site pc ran _ ih => exact .wrapper site pc ran (ih y)


theorem widths (off : Nat) (hit : off ∈ rvSites) : off + instructionWidth off ≤ 72 := by
  have all : ∀ i ∈ rvSites, i + instructionWidth i ≤ 72 := by decide +kernel
  exact all _ hit

theorem operations : rvSites.map (fun i => expand (instructionAt i)) =
    [.ITYPE (-16,r 2,r 2,.ADDI),.STORE (8,r 1,r 2,8),
     .LOAD (0,r 11,r 13,false,8),.RTYPE (r 10,r 13,r 13,.ADD),
     .LOAD (0,r 12,r 14,false,8),.STORE (64,r 14,r 13,8),
     .LOAD (48,r 13,r 5,false,8),.RTYPE (r 5,r 0,r 6,.ADD),
     .ITYPE (1,r 0,r 31,.ADDI),.SHIFTIOP (11,r 31,r 31,.SLLI),
     .RTYPE (r 31,r 6,r 6,.AND),.BTYPE (38,r 0,r 6,.BNE),
     .UTYPE (5,r 31,.LUI),.ITYPE (-1536,r 31,r 31,.ADDI),
     .RTYPE (r 31,r 5,r 5,.OR),.ITYPE (256,r 5,r 6,.ANDI),
     .BTYPE (8,r 0,r 6,.BNE),.ITYPE (1280,r 5,r 5,.ORI),
     .ITYPE (-13,r 5,r 5,.ANDI),.STORE (48,r 5,r 13,8),
     .JAL (68,r 1),.ITYPE (0,r 0,r 10,.ADDI),.LOAD (8,r 2,r 1,false,8),
     .ITYPE (16,r 2,r 2,.ADDI),.JALR (0,r 1,r 0)] := by rfl

end Quic.StreamResetLocal.RISCV64
