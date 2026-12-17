import Proofs.QuicShellClockRISCV64Exit
import Proofs.QuicShellClockPatch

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



def writer : Clock.Writer RAMMachine where
  read s v := s.mem[v.toNat]?
  write := patchRAM
  keep s t := RetainsRAM s t ∧ t.regs = s.regs ∧ ∀ i, 2^64 ≤ i → t.mem[i]? = s.mem[i]?
  self s := ⟨.refl s,rfl,fun _ _ => rfl⟩
  trans _ _ _ h k := ⟨h.1.trans k.1,k.2.1.trans h.2.1,
    fun i hi => (k.2.2 i hi).trans (h.2.2 i hi)⟩
  frame s x v := ⟨.patchByte s x v,rfl,fun i hi =>
    patchRAM_outside s x v i (by have := x.isLt;omega)⟩
  atByte := patchRAM_at
  other := fun s x y v h => patchRAM_outside s x v _ (fun eq => h (BitVec.eq_of_toNat_eq eq))

end Quic.ShellTime.RISCV64.ClockProof
