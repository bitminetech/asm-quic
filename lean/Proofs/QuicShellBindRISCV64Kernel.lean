import Proofs.QuicShellBindRISCV64Reply
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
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

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}


open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

open Quic.ShellSockaddr.RISCV64 (read)

theorem prepare (e : Loaded c l p s) (h : Positioned c p s t loc r d)
    (dest : (transfer .linuxRV q).dest = .kernel) (site : (transfer .linuxRV q).off = loc)
    (defined : Defined t q)
    (params : Arguments .linuxRV p .kernel (args t) (fun x => read t (c.physical x))
      (fun v => (mappedBytes (c.snapshot t) v 4).zeroExtend 64) q) :
    Ready c p t .kernel q := by
  refine ⟨dest,(h.stable.controls _ (by decide)).trans e.privilege,?_,h.sp,
    defined,e.native,params⟩
  rw [site];exact h.pc

end Quic.ShellUDP.Bind.RISCV64.BindProof
