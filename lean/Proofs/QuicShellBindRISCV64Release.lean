import Proofs.QuicShellBindRISCV64Write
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

open Quic.ShellBind (Report failure)
variable {r : Report}

theorem step310 (e : Loaded c l p s) (f : At c p s t 13 310) (x : Word) (hx : t.regs.get? .x20 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 310 2 .none]
      (update p t 310 2 .x10 x) ∧
    At c p s (update p t 310 2 .x10 x) 13 312 := by
  refine regStep e f (by decide) (by decide) (decoded310 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 310 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write10 u x
    have wr2 : (wX_bits (r 10) (0#64+x)).run u = .ok () (put u .x10 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 20) (r 10) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 310 (by decide)]
    rfl

theorem step312 (e : Loaded c l p s) (f : At c p s t 13 312) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 312 4 .none]
      (update p t 312 4 .x17 57) ∧
    At c p s (update p t 312 4 .x17 57) 13 316 := by
  refine regStep e f (by decide) (by decide) (decoded312 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 312 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 57 (r 0) (r 17) 0 zero (write17 u 57)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 312 (by decide)]
    rfl

theorem closeArgs_linux (e : Loaded c l p s)
    (h : Positioned c p s u 310 r (some fd)) :
    ∃ t, Segment (engine c p env) p.ret u
        [cpu .bind .linuxRV p 310 2 .none,cpu .bind .linuxRV p 312 4 .none] t ∧
      Positioned c p s t 316 r (some fd) ∧ Ready c p t .kernel (.provider (.close fd)) := by
  let v111 := update p u 310 2 .x10 fd
  obtain ⟨run111,f111⟩ := step310 (env := env) e h.toAt fd (h.handle fd rfl)
  let v112 := update p v111 312 4 .x17 57
  obtain ⟨run112,f112⟩ := step312 (env := env) e f111
  have r9 := ((updateOther p v111 312 4 .x17 .x9 57 (by decide) (by decide) (by decide)).trans ((updateOther p u 310 2 .x10 .x9 fd (by decide) (by decide) (by decide)).trans h.ctx))
  have r18 := ((updateOther p v111 312 4 .x17 .x18 57 (by decide) (by decide) (by decide)).trans ((updateOther p u 310 2 .x10 .x18 fd (by decide) (by decide) (by decide)).trans h.input))
  have r19 := ((updateOther p v111 312 4 .x17 .x19 57 (by decide) (by decide) (by decide)).trans ((updateOther p u 310 2 .x10 .x19 fd (by decide) (by decide) (by decide)).trans h.output))
  have r20 := ((updateOther p v111 312 4 .x17 .x20 57 (by decide) (by decide) (by decide)).trans ((updateOther p u 310 2 .x10 .x20 fd (by decide) (by decide) (by decide)).trans (h.handle fd rfl)))
  have r10 := ((updateOther p v111 312 4 .x17 .x10 57 (by decide) (by decide) (by decide)).trans (updateHit p u 310 2 .x10 fd (by decide)))
  have r17 := (updateHit p v111 312 4 .x17 57 (by decide))
  have pos : Positioned c p s v112 316 r (some fd) := by
    refine ⟨f112,r9,r18,r19,?_,h.draft⟩
    intro x hx
    cases hx
    exact r20
  refine ⟨v112,(run111.append run112),pos,prepare e pos rfl rfl ?_ ?_⟩
  · simp only [Defined];erw [r17,r10];simp
  · simp only [Arguments,args];erw [r17,r10]
    exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem retire_linux (e : Loaded c l p s) (grants : ShellBind.Allowed .linux w env)
    (h : Positioned c p s u 306 (started .linux) (some fd)) :
    let q := Query.provider (.close fd)
    Block (model c) p u env q (closePlan p q .linuxRV)
      (fun t => Positioned c p s t 324 (failure .linux env (some fd)) (some fd)) := by
  intro q
  obtain ⟨v,store,hv⟩ := store_handle_linux (env := env) e h
  obtain ⟨a,run,pos,params⟩ := closeArgs_linux (env := env) e hv
  have call := kernel e grants pos (by decide) (by decide) (.close fd) params
  refine Block.chain (zs := [cpu .bind .linuxRV p 320 4 (.store 16 8)])
    (store.append run) call rfl ?_
  intro t reply
  obtain ⟨x,hx,returned⟩ := reply.returned
  change x = env.release.close at returned
  subst x
  obtain ⟨z,save,hz⟩ := store_close_linux (env := env) e reply.toPositioned _ hx
  exact ⟨z,save,hz⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
