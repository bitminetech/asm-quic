import Proofs.QuicShellBindRISCV64SocketArgs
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
variable {r : Report}

theorem step100 (e : Loaded c l p s) (f : At c p s t 13 100) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 100 2 .none]
      (update p t 100 2 .x31 (-4096)) ∧
    At c p s (update p t 100 2 .x31 (-4096)) 13 102 := by
  refine regStep e f (by decide) (by decide) (decoded100 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 100 2
    change (execute_UTYPE 1048575 (r 31) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write31]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 100 (by decide)]
    rfl

theorem step102 (e : Loaded c l p s) (f : At c p s t 13 102)
    (src : t.regs.get? .x31 = some (-4096)) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 102 2 .none]
      (update p t 102 2 .x31 (-4095)) ∧
    At c p s (update p t 102 2 .x31 (-4095)) 13 104 := by
  refine regStep e f (by decide) (by decide) (decoded102 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 102 2
    have rx := read31 u (-4096) ((read_put_other _ .nextPC .x31 _ (by decide)).trans src)
    exact add_immediate 1 (r 31) (r 31) (-4096) rx (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 102 (by decide)]
    rfl

theorem take104 (e : Loaded c l p s) (f : At c p s t 13 104)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 104 4 .none]
      (branch p t 104 4 324 true) ∧
    At c p s (branch p t 104 4 324 true) 13 324 := by
  let u := stage p t 104 4
  have fu := f.toSaved.nextPC 104 4
  have atPC : u.regs.get? .PC = some (plus p.entry 104) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 324 (by decide)
  have destination : plus p.entry 104 + sign_extend (m := 64) (((220)) : BitVec 13) =
      plus p.entry 324 := by
    change plus p.entry 104 + ((220) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 324) (by decide)
  have effect : (executeSite (.BTYPE ((220), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 324)) := by
    change (execute_BTYPE (220) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .bind p t = some ⟨plus p.entry 104,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 104 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded104 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 104 4 324 true .x2 (by decide) (by decide)).trans f.sp

theorem skip104 (e : Loaded c l p s) (f : At c p s t 13 104)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 104 4 .none]
      (branch p t 104 4 108 false) ∧
    At c p s (branch p t 104 4 108 false) 13 108 := by
  let u := stage p t 104 4
  have fu := f.toSaved.nextPC 104 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((220), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (220) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .bind p t = some ⟨plus p.entry 104,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 104 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded104 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 104 4 108 false .x2 (by decide) (by decide)).trans f.sp

theorem step108 (e : Loaded c l p s) (f : At c p s t 13 108) (x : Word) (hx : t.regs.get? .x10 = some x) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 108 2 .none]
      (update p t 108 2 .x20 x) ∧
    At c p s (update p t 108 2 .x20 x) 13 110 := by
  refine regStep e f (by decide) (by decide) (decoded108 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 108 2
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write20 u x
    have wr2 : (wX_bits (r 20) (0#64+x)).run u = .ok () (put u .x20 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 10) (r 20) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 108 (by decide)]
    rfl

theorem socketResult_linux (e : Loaded c l p s) (grants : ShellBind.Allowed .linux w env)
    (h : Resumed c p s u 100 r none env (.provider (ShellBind.socket .linux w.address.family)))
    (bad : Bool) (test : decide (env.socket = none) = bad) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 100 2 .none,cpu .bind .linuxRV p 102 2 .none,
       cpu .bind .linuxRV p 104 4 .none] t ∧
      Positioned c p s t (if bad then 324 else 108) r none ∧
      ∃ v, t.regs.get? .x10 = some v ∧ socketReturned .linux v env.socket := by
  obtain ⟨v,hv,result⟩ := h.returned
  have returned : socketReturned .linux v env.socket := result
  have check : zopz0zKzJ_u v (-4095) = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    have failed : 2^64-4095 ≤ v.toNat ↔ env.socket = none := socketFailed grants returned
    rw [← failed]
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  let v37 := update p u 100 2 .x31 (-4096)
  obtain ⟨run37,f37⟩ := step100 (env := env) e h.toAt
  let v38 := update p v37 102 2 .x31 (-4095)
  obtain ⟨run38,f38⟩ := step102 (env := env) e f37 (updateHit p u 100 2 .x31 (-4096) (by decide))
  have r9 := ((updateOther p v37 102 2 .x31 .x9 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 100 2 .x31 .x9 (-4096) (by decide) (by decide) (by decide)).trans h.ctx))
  have r18 := ((updateOther p v37 102 2 .x31 .x18 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 100 2 .x31 .x18 (-4096) (by decide) (by decide) (by decide)).trans h.input))
  have r19 := ((updateOther p v37 102 2 .x31 .x19 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 100 2 .x31 .x19 (-4096) (by decide) (by decide) (by decide)).trans h.output))
  have r10 := ((updateOther p v37 102 2 .x31 .x10 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 100 2 .x31 .x10 (-4096) (by decide) (by decide) (by decide)).trans hv))
  have r31 := (updateHit p v37 102 2 .x31 (-4095) (by decide))
  cases bad with
  | false =>
    obtain ⟨edge,after⟩ := skip104 (env := env) e f38 v r10 (-4095) r31 check
    exact ⟨_,(run37.append run38).append edge,⟨after,⟨(branchOther p v38 104 4 108 false .x9 (by decide) (by decide)).trans r9,
      (branchOther p v38 104 4 108 false .x18 (by decide) (by decide)).trans r18,
      (branchOther p v38 104 4 108 false .x19 (by decide) (by decide)).trans r19,
      (fun _ he => by cases he),h.draft⟩⟩,v,(branchOther p v38 104 4 108 false .x10 (by decide) (by decide)).trans r10,returned⟩
  | true =>
    obtain ⟨edge,after⟩ := take104 (env := env) e f38 v r10 (-4095) r31 check
    exact ⟨_,(run37.append run38).append edge,⟨after,⟨(branchOther p v38 104 4 324 true .x9 (by decide) (by decide)).trans r9,
      (branchOther p v38 104 4 324 true .x18 (by decide) (by decide)).trans r18,
      (branchOther p v38 104 4 324 true .x19 (by decide) (by decide)).trans r19,
      (fun _ he => by cases he),h.draft⟩⟩,v,(branchOther p v38 104 4 324 true .x10 (by decide) (by decide)).trans r10,returned⟩

theorem saveHandle_linux (e : Loaded c l p s) (h : Positioned c p s u 108 r none)
    (got : ∃ v, u.regs.get? .x10 = some v ∧ socketReturned .linux v (some fd)) :
    ∃ t, Segment (engine c p env) p.ret u (savedPlan p .linuxRV) t ∧
      Positioned c p s t 110 r (some fd) := by
  obtain ⟨v,hv,eq⟩ := got
  change v = fd at eq
  subst v
  obtain ⟨run,atPC⟩ := step108 (env := env) e h.toAt fd hv
  refine ⟨_,run,⟨atPC,⟨(updateOther p u 108 2 .x20 .x9 fd (by decide) (by decide) (by decide)).trans h.ctx,
    (updateOther p u 108 2 .x20 .x18 fd (by decide) (by decide) (by decide)).trans h.input,
    (updateOther p u 108 2 .x20 .x19 fd (by decide) (by decide) (by decide)).trans h.output,
    ?_,h.draft⟩⟩⟩
  intro v hv
  cases hv
  exact updateHit _ _ _ _ _ _ (by decide)

end Quic.ShellUDP.Bind.RISCV64.BindProof
