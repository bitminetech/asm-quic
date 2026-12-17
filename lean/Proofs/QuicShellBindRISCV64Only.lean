import Proofs.QuicShellBindRISCV64Test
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

theorem only_linux (e : Loaded c l p s)
    (grants : ShellBind.Allowed .linux w env)
    (input : Inputs .linux ((model c).reader s) p w) (v6 : w.address.family = .ipv6)
    (h : Positioned c p s u 110 r (some fd)) :
    let q := Query.provider (ShellBind.only .linux fd)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => Positioned c p s t (if env.only.setWidth 32 ≠ 0 then 306 else 146) r (some fd)) := by
  intro q
  obtain ⟨v,route,hv⟩ := family_linux (env := env) e h input
  rw [v6,if_neg (by decide)] at hv
  obtain ⟨x,store,hx,value⟩ := prime_only_linux (env := env) e hv
  obtain ⟨a,run,pos,_,params⟩ := args_only_linux (env := env) e hx value
  have plain : Plain q := .option _ _ _ _
  have call := kernel e grants pos (by decide) (by decide) plain params
  refine Block.chain (zs := [cpu .bind .linuxRV p 144 2 .none]) (route.append (store.append run)) call rfl ?_
  intro t reply
  obtain ⟨x,hx,code⟩ := reply.returned
  change x = env.only at code
  subst x
  obtain ⟨v,test,out,_⟩ := test_only_linux (env := env) e reply.toPositioned env.only grants.only hx
  exact ⟨v,test,out⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
