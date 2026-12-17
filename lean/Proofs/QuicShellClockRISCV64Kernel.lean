import Proofs.QuicShellClockRISCV64Prefix
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}



theorem beforeLimit (x : Word) (small : x.toNat < 32) : zopz0zKzJ_u x 32 = false := by
  simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
  omega

theorem noProgress (x : Word) (bad : x = 0 ∨ 2^64 - 4095 ≤ x.toNat) :
    zopz0zKzJ_s 0#64 x = true := by
  rcases bad with rfl | bad
  · rfl
  simp [zopz0zKzJ_s,BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem progress (x : Word) (good : 0 < x.toNat ∧ x.toNat ≤ 32) :
    zopz0zKzJ_s 0#64 x = false := by
  simp [zopz0zKzJ_s,BitVec.toInt_eq_toNat_cond]
  split <;> omega

end Quic.ShellTime.RISCV64.ClockProof
