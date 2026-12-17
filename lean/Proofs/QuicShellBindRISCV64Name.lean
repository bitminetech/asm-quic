import Proofs.QuicShellBindRISCV64NameReply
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

open Quic.ShellSockaddr.RISCV64 (read)

def Named (c : Layout) (p : Key) (w : Input) (env : Replies) (m : RAMMachine) :=
  Delivered .linuxRV p w.address.family env (fun x => read m (c.physical x))
    (fun x => (mappedBytes (c.snapshot m) x 2).zeroExtend 64)
    (fun x => (mappedBytes (c.snapshot m) x 4).zeroExtend 64)

theorem Named.same (h : Named c p w env t) (eq : u.mem = t.mem) :
    Named c p w env u := by
  unfold Named Layout.snapshot Quic.ShellSockaddr.RISCV64.read at *
  rw [eq];exact h

theorem name_linux (e : Loaded c l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s u 220 r (some fd)) :
    let q := Query.provider (.name fd w.address.family 32)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => Positioned c p s t (if env.name.setWidth 32 ≠ 0 then 306 else 248) r (some fd) ∧
        (env.name.setWidth 32 = 0 → Named c p w env t)) := by
  intro q
  obtain ⟨x,store,hx,value⟩ := prime_name_linux (env := env) e h
  obtain ⟨a,run,pos,params⟩ := args_name_linux (env := env) e w hx value
  have call := kernelName (env := env) e pos (by decide) (by decide) params
  refine Block.chain (zs := [cpu .bind .linuxRV p 240 2 .none,cpu .bind .linuxRV p 242 2 .none,cpu .bind .linuxRV p 244 4 .none]) (store.append run) call rfl ?_
  intro t reply
  obtain ⟨x,hx,result⟩ := reply.returned
  have eq : x = env.name := result.1
  subst x
  obtain ⟨v,test,out,same⟩ := test_name_linux (env := env) e reply.toPositioned env.name grants.name hx
  refine ⟨v,test,out,?_⟩
  intro ok
  exact Named.same (t := t) (result.2 ok) same

end Quic.ShellUDP.Bind.RISCV64.BindProof
