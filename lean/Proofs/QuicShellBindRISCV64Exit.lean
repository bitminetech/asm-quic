import Proofs.QuicShellBindRISCV64Release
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

theorem step302 (e : Loaded c l p s) (f : At c p s t 13 302) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 302 2 .none]
      (update p t 302 2 .x10 0) ∧
    At c p s (update p t 302 2 .x10 0) 13 304 := by
  refine regStep e f (by decide) (by decide) (decoded302 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 302 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 0 (r 0) (r 10) 0 zero (write10 u 0)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 302 (by decide)]
    rfl

theorem step324 (e : Loaded c l p s) (f : At c p s t 13 324) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 324 2 .none]
      (update p t 324 2 .x10 0) ∧
    At c p s (update p t 324 2 .x10 0) 13 326 := by
  refine regStep e f (by decide) (by decide) (decoded324 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 324 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 0 (r 0) (r 10) 0 zero (write10 u 0)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 324 (by decide)]
    rfl

theorem take304 (e : Loaded c l p s) (f : At c p s t 13 304) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 304 2 .none]
      (branch p t 304 2 326 true) ∧
    At c p s (branch p t 304 2 326 true) 13 326 := by
  let u := stage p t 304 2
  have fu := f.toSaved.nextPC 304 2
  have atPC : u.regs.get? .PC = some (plus p.entry 304) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 326 (by decide)
  have destination : plus p.entry 304 + sign_extend (m := 64) ((22) : BitVec 21) =
      plus p.entry 326 := by
    change plus p.entry 304 + (22 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 326) (by decide)
  have effect : (executeSite (.C_J (11))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 326)) := by
    have j := jump u _ (plus p.entry 306) (22) atPC (read_put _ _ _)
      (by rw [destination];exact aligned) (zca e fu.stable)
    rw [destination] at j
    exact j
  have obs : observe .bind p t = some ⟨plus p.entry 304,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 304 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded304 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 304 2 326 true .x2 (by decide) (by decide)).trans f.sp


theorem sameReader (c : Layout) (t u : RAMMachine) (mem : t.mem = u.mem) :
    (model c).reader t = (model c).reader u := by
  change Reader.mk _ _ = Reader.mk _ _
  congr 1
  · funext a
    exact congrArg some (wordCongr (t := t) (s := u) (fun _ _ => by rw [mem]))
  · funext a
    change Quic.ShellSockaddr.RISCV64.read t _ = Quic.ShellSockaddr.RISCV64.read u _
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [mem]

theorem conclude_linux (e : Loaded c l p s)
    (h : At c p s u 13 326)
    (code : (model c).status u = some (ShellBind.result .linux w env).status)
    (out : Published p ((model c).reader s) ((model c).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine c p env) p.ret u [] (finishPlan p .linuxRV) ((model c).Post p s w env) := by
  obtain ⟨t,run,saved,back,abi,returned,mem⟩ := epilogue (env := env) e h code
  have same := sameReader c t u mem
  have frame : (model c).frame p s t := ⟨saved.stable.resident,saved.frame⟩
  have post : (model c).Post p s w env t := by
    refine ⟨abi,frame,returned,?_⟩
    rw [same];exact out
  exact run.thenRun (ys := []) (.done back post)

theorem failure_linux (e : Loaded c l p s)
    (h : At c p s u 13 324)
    (code : (ShellBind.result .linux w env).status = 0)
    (out : Published p ((model c).reader s) ((model c).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine c p env) p.ret u [] (failurePlan p .linuxRV ++ finishPlan p .linuxRV)
      ((model c).Post p s w env) := by
  let v := update p u 324 2 .x10 0
  obtain ⟨first,hv⟩ := step324 (env := env) e h
  have status : v.regs.get? .x10 = some 0 := updateHit _ _ _ _ _ _ (by decide)
  exact first.thenRun (conclude_linux e hv (by rw [code];exact status) out)

theorem success_linux (e : Loaded c l p s)
    (h : At c p s u 13 302)
    (code : (ShellBind.result .linux w env).status = 0)
    (out : Published p ((model c).reader s) ((model c).reader u)
      (ShellBind.result .linux w env)) :
    Executes (engine c p env) p.ret u [] (successPlan p .linuxRV ++ finishPlan p .linuxRV)
      ((model c).Post p s w env) := by
  let v := update p u 302 2 .x10 0
  obtain ⟨first,hv⟩ := step302 (env := env) e h
  have status : v.regs.get? .x10 = some 0 := updateHit _ _ _ _ _ _ (by decide)
  obtain ⟨edge,after⟩ := take304 (env := env) e hv
  have last := (branchOther p v 304 2 326 true .x10 (by decide) (by decide)).trans status
  exact (first.append edge).thenRun (conclude_linux e after (by rw [code];exact last) out)


end Quic.ShellUDP.Bind.RISCV64.BindProof
