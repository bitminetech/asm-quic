import Proofs.QuicShellBindRISCV64Status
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

open Quic.ShellBind (Outcome Report)
variable {r : Report} {o : Outcome}

theorem attach_linux (e : Loaded c l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Encoded c p s w r fd u) :
    let q := Query.provider (ShellBind.bind .linux fd w.address)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => Positioned c p s t (if env.bind.setWidth 32 ≠ 0 then 306 else 220) r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,params⟩ := args_attach_linux (env := env) e h
  have plain : Plain q := .attach _ _
  have call := kernel e grants pos (by decide) (by decide) plain params
  refine Block.chain (zs := [cpu .bind .linuxRV p 212 2 .none,cpu .bind .linuxRV p 214 2 .none,cpu .bind .linuxRV p 216 4 .none]) run call rfl ?_
  intro t reply
  obtain ⟨x,hx,result⟩ := reply.returned
  have eq : x = env.bind := result
  subst x
  obtain ⟨v,test,out,same⟩ := test_attach_linux (env := env) e reply.toPositioned env.bind grants.bind hx
  exact ⟨v,test,out⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
