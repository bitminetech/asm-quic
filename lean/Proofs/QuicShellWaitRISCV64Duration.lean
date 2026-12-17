import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Count
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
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




open Quic.ShellWait (delay)




open Quic.ShellWait (Resources)



theorem duration (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    (sample : Monotonic .linux) (now : Word) (time : FirstLinux c p s w sample u)
    (value : sample.read = some now) :
    ∃ t, Segment (engine c p) p.ret u (Wait.durationPath .linuxRV p w.deadline now) t ∧
      Loop c p s w (delay w.deadline now) 0 120 t := by
  obtain ⟨v,first,h,arg,pair⟩ := toCount e sample now time value
  obtain ⟨t,last,loop⟩ := count e input h arg _ pair
  exact ⟨t,first.append last,loop⟩

end Quic.ShellTime.RISCV64.WaitProof
