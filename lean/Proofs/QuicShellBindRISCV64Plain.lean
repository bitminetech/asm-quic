import Proofs.QuicShellBindRISCV64Clear
import Proofs.QuicShellBindPlain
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

theorem possible {q : Query} (h : Plain q) (grants : ShellBind.Allowed .linux w env)
    (u : RAMMachine) (pos : Word) (pc : u.regs.get? .PC = some pos) :
    ∃ t, Reply c p env q u t := by
  obtain ⟨v,hv⟩ := h.response (a := .linuxRV) grants p
  exact ⟨put (put (put u .x10 v) .nextPC (pos+4)) .PC (pos+4),
    ⟨v,pos,pc,rfl,hv _ _ _⟩,RetainsRAM.refl u,fun _ _ => rfl⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
