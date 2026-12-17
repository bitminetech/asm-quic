import Proofs.QuicShellBindRISCV64Keep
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

theorem enterRecv_linux (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (h : Positioned c p s u (if w.address.family = .ipv4 then 110 else 146) r (some fd)) :
    ∃ t, Segment (engine c p env) p.ret u
        (if w.address.family = .ipv4 then familyPlan p .linuxRV else []) t ∧
      Positioned c p s t 146 r (some fd) := by
  split at h
  · rename_i eq
    obtain ⟨t,path,atPC⟩ := family_linux (env := env) e h input
    rw [if_pos eq] at atPC ⊢
    exact ⟨t,path,atPC⟩
  · rename_i eq
    rw [if_neg eq];exact ⟨u,.nil _,h⟩

theorem recv_linux (e : Loaded c l p s)
    (grants : ShellBind.Allowed .linux w env)
    (input : Inputs .linux ((model c).reader s) p w)
    (h : Positioned c p s u (if w.address.family = .ipv4 then 110 else 146) r (some fd)) :
    let q := Query.provider (ShellBind.buffer .linux fd true)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => Positioned c p s t 170 r (some fd) ∧ intAt c t (optPtr .linuxRV p) = 4194304) := by
  intro q
  obtain ⟨v,route,hv⟩ := enterRecv_linux (env := env) e input h
  obtain ⟨x,store,hx,value⟩ := prime_recv_linux (env := env) e hv
  obtain ⟨a,run,pos,held,params⟩ := args_recv_linux (env := env) e hx value
  have plain : Plain q := .option _ _ _ _
  have call := kernelKeep e grants pos (by decide) (by decide) plain params
  refine Block.chain (zs := []) (route.append (store.append run)) call ?_ ?_
  · cases w.address.family <;> rfl
  · rintro t ⟨reply,kept⟩
    exact ⟨t,.nil _,reply.toPositioned,kept.trans held⟩

theorem send_linux (e : Loaded c l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s u 170 r (some fd))
    (value : intAt c u (optPtr .linuxRV p) = 4194304) :
    let q := Query.provider (ShellBind.buffer .linux fd false)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => Positioned c p s t 188 r (some fd)) := by
  intro q
  obtain ⟨a,run,pos,_,params⟩ := args_send_linux (env := env) e h value
  have plain : Plain q := .option _ _ _ _
  have call := kernel e grants pos (by decide) (by decide) plain params
  refine Block.chain (zs := []) run call rfl ?_
  exact fun t reply => ⟨t,.nil _,reply.toPositioned⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
