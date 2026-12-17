import Proofs.QuicShellBindRISCV64Socket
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

theorem step110 (e : Loaded c l p s) (f : At c p s t 13 110)
    (src : t.regs.get? .x18 = some p.input) (value : Word)
    (val : mappedBytes c.mapping p.input 8 = value) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 110 4 (.request 0 8)]
      (update p t 110 4 .x5 value) ∧
    At c p s (update p t 110 4 .x5 value) 13 114 := by
  refine regStep e f (by decide) (by decide) (decoded110 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 110 4
    have fu := f.toSaved.nextPC 110 4
    have src' := read18 u _ ((read_put_other _ .nextPC .x18 _ (by decide)).trans src)
    change (execute_LOAD 0 (r 18) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 18) (0#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.inputRead u fu.stable 0 (by decide) (by decide)
      rw [← val,BitVec.add_zero]
      simpa [plus] using grant
    · rw [BitVec.add_zero];exact e.geometry.requestAlign
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 110 (by decide)]
    change (do let x ← t.regs.get? .x18
               pure (⟨plus p.entry 110,4,[(.read,x+0,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus]

theorem step114 (e : Loaded c l p s) (f : At c p s t 13 114) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 114 2 .none]
      (update p t 114 2 .x6 6) ∧
    At c p s (update p t 114 2 .x6 6) 13 116 := by
  refine regStep e f (by decide) (by decide) (decoded114 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 114 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 6 (r 0) (r 6) 0 zero (write6 u 6)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 114 (by decide)]
    rfl

theorem take116 (e : Loaded c l p s) (f : At c p s t 13 116)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : x ≠ y) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 116 4 .none]
      (branch p t 116 4 146 true) ∧
    At c p s (branch p t 116 4 146 true) 13 146 := by
  let u := stage p t 116 4
  have fu := f.toSaved.nextPC 116 4
  have atPC : u.regs.get? .PC = some (plus p.entry 116) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 146 (by decide)
  have destination : plus p.entry 116 + sign_extend (m := 64) (((30)) : BitVec 13) =
      plus p.entry 146 := by
    change plus p.entry 116 + ((30) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 146) (by decide)
  have effect : (executeSite (.BTYPE ((30), r 6, r 5, .BNE))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 146)) := by
    change (execute_BTYPE (30) (r 6) (r 5) .BNE).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,RETIRE_SUCCESS]
    simp [test]
    rw [run_read u .PC _ atPC]
    change (jump_to (plus p.entry 116 + sign_extend (m := 64) (30#13))).run u = _
    erw [destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .bind p t = some ⟨plus p.entry 116,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 116 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded116 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 116 4 146 true .x2 (by decide) (by decide)).trans f.sp

theorem skip116 (e : Loaded c l p s) (f : At c p s t 13 116)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : x = y) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 116 4 .none]
      (branch p t 116 4 120 false) ∧
    At c p s (branch p t 116 4 120 false) 13 120 := by
  let u := stage p t 116 4
  have fu := f.toSaved.nextPC 116 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((30), r 6, r 5, .BNE))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (30) (r 6) (r 5) .BNE).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,RETIRE_SUCCESS]
    simp [test]
  have obs : observe .bind p t = some ⟨plus p.entry 116,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 116 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded116 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 116 4 120 false .x2 (by decide) (by decide)).trans f.sp


theorem family_linux (e : Loaded c l p s) (h : Positioned c p s u 110 r (some fd))
    (input : Inputs .linux ((model c).reader s) p w) :
    ∃ t, Segment (engine c p env) p.ret u (familyPlan p .linuxRV) t ∧
      Positioned c p s t (if w.address.family = .ipv4 then 146 else 120) r (some fd) := by
  let code := BitVec.ofNat 64 w.address.family.portableCode
  let v41 := update p u 110 4 .x5 code
  obtain ⟨run41,f41⟩ := step110 (env := env) e h.toAt h.input code (familyAt e input)
  let v42 := update p v41 114 2 .x6 6
  obtain ⟨run42,f42⟩ := step114 (env := env) e f41
  have r9 := ((updateOther p v41 114 2 .x6 .x9 6 (by decide) (by decide) (by decide)).trans ((updateOther p u 110 4 .x5 .x9 code (by decide) (by decide) (by decide)).trans h.ctx))
  have r18 := ((updateOther p v41 114 2 .x6 .x18 6 (by decide) (by decide) (by decide)).trans ((updateOther p u 110 4 .x5 .x18 code (by decide) (by decide) (by decide)).trans h.input))
  have r19 := ((updateOther p v41 114 2 .x6 .x19 6 (by decide) (by decide) (by decide)).trans ((updateOther p u 110 4 .x5 .x19 code (by decide) (by decide) (by decide)).trans h.output))
  have r20 := ((updateOther p v41 114 2 .x6 .x20 6 (by decide) (by decide) (by decide)).trans ((updateOther p u 110 4 .x5 .x20 code (by decide) (by decide) (by decide)).trans (h.handle fd rfl)))
  have r5 := ((updateOther p v41 114 2 .x6 .x5 6 (by decide) (by decide) (by decide)).trans (updateHit p u 110 4 .x5 code (by decide)))
  have r6 := (updateHit p v41 114 2 .x6 6 (by decide))
  cases fam : w.address.family with
  | ipv4 =>
    have test : code ≠ 6 := by unfold code;rw [fam];decide
    obtain ⟨edge,after⟩ := take116 (env := env) e f42 code r5 6 r6 test
    refine ⟨_,(run41.append run42).append edge,after,⟨(branchOther p v42 116 4 146 true .x9 (by decide) (by decide)).trans r9,
      (branchOther p v42 116 4 146 true .x18 (by decide) (by decide)).trans r18,
      (branchOther p v42 116 4 146 true .x19 (by decide) (by decide)).trans r19,?_,h.draft⟩⟩
    intro v hv
    cases hv
    exact (branchOther p v42 116 4 146 true .x20 (by decide) (by decide)).trans r20
  | ipv6 =>
    have test : code = 6 := by unfold code;rw [fam];decide
    obtain ⟨edge,after⟩ := skip116 (env := env) e f42 code r5 6 r6 test
    refine ⟨_,(run41.append run42).append edge,after,⟨(branchOther p v42 116 4 120 false .x9 (by decide) (by decide)).trans r9,
      (branchOther p v42 116 4 120 false .x18 (by decide) (by decide)).trans r18,
      (branchOther p v42 116 4 120 false .x19 (by decide) (by decide)).trans r19,?_,h.draft⟩⟩
    intro v hv
    cases hv
    exact (branchOther p v42 116 4 120 false .x20 (by decide) (by decide)).trans r20

end Quic.ShellUDP.Bind.RISCV64.BindProof
