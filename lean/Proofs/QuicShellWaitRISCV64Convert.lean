import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Pair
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

theorem toCount (e : Loaded c l p s) {w : Resources} (sample : Monotonic .linux)
    (now : Word) (input : FirstLinux c p s w sample u) (value : sample.read = some now) :
    ∃ t, Segment (engine c p) p.ret u (Wait.readPlan p .linuxRV ++ Wait.subtractPlan p .linuxRV ++
      (if w.deadline < now then Wait.expiredPlan p .linuxRV else []) ++ Wait.limitPlan p .linuxRV ++
      (if w.deadline.toNat-now.toNat < 60000000 then [] else Wait.clampPlan p .linuxRV) ++
      Wait.convertPlan p .linuxRV) t ∧
      At c p s t 13 114 ∧ t.regs.get? .x9 = some p.arg ∧ Timeout c (delay w.deadline now) t := by
  cases sample with
  | error code err => contradiction
  | linux ts fits =>
    obtain ⟨a,read,f,arg,dl,divisor,scale,time⟩ := readTime e ts fits input
    have eq : BitVec.ofNat 64 ts.micros = now := Option.some.inj value
    rw [eq] at time
    obtain ⟨b,diff,g,ptr,d,k,num⟩ := remaining e f w.deadline now divisor scale arg dl time
    obtain ⟨z,cap,h,addr,d',k',us⟩ := clamp e g w.deadline now d k ptr num
    obtain ⟨t,stores,res⟩ := convert e h (delay w.deadline now) (Nat.min_le_left _ _) addr d' k' us
    have all := read.append (diff.append (cap.append stores))
    refine ⟨t,?_,res⟩
    simpa only [List.append_assoc] using all

end Quic.ShellTime.RISCV64.WaitProof
