import Proofs.QuicShellBindRISCV64Buffer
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
variable {r : Report} {d : Option Word}

theorem take144 (e : Loaded c l p s) (f : At c p s t 13 144)
    (x : Word) (hx : t.regs.get? .x10 = some x)
    (test : (x != (0 : Word)) = true) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 144 2 .none]
      (branch p t 144 2 306 true) ∧
    At c p s (branch p t 144 2 306 true) 13 306 := by
  let u := stage p t 144 2
  have fu := f.toSaved.nextPC 144 2
  have atPC : u.regs.get? .PC = some (plus p.entry 144) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 306 (by decide)
  have destination : plus p.entry 144 + sign_extend (m := 64) ((162) : BitVec 13) =
      plus p.entry 306 := by
    change plus p.entry 144 + (162 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 306) (by decide)
  have effect : (executeSite (.C_BNEZ (81, .Cregidx 2))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 306)) := by
    change (execute_BTYPE 162 (r 0) (r 10) .BNE).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry : (rX_bits (r 0)).run u = .ok 0 u := rfl
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .bind p t = some ⟨plus p.entry 144,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 144 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded144 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 144 2 306 true .x2 (by decide) (by decide)).trans f.sp

theorem skip144 (e : Loaded c l p s) (f : At c p s t 13 144)
    (x : Word) (hx : t.regs.get? .x10 = some x)
    (test : (x != (0 : Word)) = false) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 144 2 .none]
      (branch p t 144 2 146 false) ∧
    At c p s (branch p t 144 2 146 false) 13 146 := by
  let u := stage p t 144 2
  have fu := f.toSaved.nextPC 144 2
  have fv := fu
  have effect : (executeSite (.C_BNEZ (81, .Cregidx 2))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 162 (r 0) (r 10) .BNE).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry : (rX_bits (r 0)).run u = .ok 0 u := rfl
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .bind p t = some ⟨plus p.entry 144,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 144 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded144 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 144 2 146 false .x2 (by decide) (by decide)).trans f.sp

theorem test_only_linux (e : Loaded c l p s)
    (h : Positioned c p s u 144 r d) (code : Word)
    (allowed : ShellClose.Allowed .linux code) (value : u.regs.get? .x10 = some code) :
    ∃ t, Segment (engine c p env) p.ret u [cpu .bind .linuxRV p 144 2 .none] t ∧
      Positioned c p s t (if code.setWidth 32 ≠ 0 then 306 else 146) r d ∧ t.mem = u.mem := by
  split
  · rename_i eq
    have cond : (code != (0 : Word)) = true := by
      simp
      exact fun bad => eq ((linuxSuccess allowed).mp bad)
    obtain ⟨edge,after⟩ := take144 (env := env) e h.toAt code value cond
    exact ⟨_,edge,⟨after,⟨(branchOther p u 144 2 306 true .x9 (by decide) (by decide)).trans h.ctx,
      (branchOther p u 144 2 306 true .x18 (by decide) (by decide)).trans h.input,
      (branchOther p u 144 2 306 true .x19 (by decide) (by decide)).trans h.output,
      (fun f hf => (branchOther p u 144 2 306 true .x20 (by decide) (by decide)).trans (h.handle f hf)),h.draft⟩⟩,rfl⟩
  · rename_i eq
    have cond : (code != (0 : Word)) = false := by
      simp
      exact (linuxSuccess allowed).mpr (Classical.byContradiction eq)
    obtain ⟨edge,after⟩ := skip144 (env := env) e h.toAt code value cond
    exact ⟨_,edge,⟨after,⟨(branchOther p u 144 2 146 false .x9 (by decide) (by decide)).trans h.ctx,
      (branchOther p u 144 2 146 false .x18 (by decide) (by decide)).trans h.input,
      (branchOther p u 144 2 146 false .x19 (by decide) (by decide)).trans h.output,
      (fun f hf => (branchOther p u 144 2 146 false .x20 (by decide) (by decide)).trans (h.handle f hf)),h.draft⟩⟩,rfl⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
