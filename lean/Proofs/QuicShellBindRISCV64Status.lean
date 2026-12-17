import Proofs.QuicShellBindRISCV64Params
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

theorem linuxFailure {code : Word} (allowed : ShellClose.Allowed .linux code) :
    2^64-4095 ≤ code.toNat ↔ code.setWidth 32 ≠ 0 := by
  rw [Ne,← linuxSuccess allowed]
  change code = 0 ∨ 2^64 - 4095 ≤ code.toNat at allowed
  constructor
  · rintro ge rfl;contradiction
  · exact fun h => allowed.resolve_left h

theorem step212 (e : Loaded c l p s) (f : At c p s t 13 212) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 212 2 .none]
      (update p t 212 2 .x31 (-4096)) ∧
    At c p s (update p t 212 2 .x31 (-4096)) 13 214 := by
  refine regStep e f (by decide) (by decide) (decoded212 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 212 2
    change (execute_UTYPE 1048575 (r 31) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write31]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 212 (by decide)]
    rfl

theorem step214 (e : Loaded c l p s) (f : At c p s t 13 214)
    (src : t.regs.get? .x31 = some (-4096)) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 214 2 .none]
      (update p t 214 2 .x31 (-4095)) ∧
    At c p s (update p t 214 2 .x31 (-4095)) 13 216 := by
  refine regStep e f (by decide) (by decide) (decoded214 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 214 2
    have rx := read31 u (-4096) ((read_put_other _ .nextPC .x31 _ (by decide)).trans src)
    exact add_immediate 1 (r 31) (r 31) (-4096) rx (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 214 (by decide)]
    rfl

theorem take216 (e : Loaded c l p s) (f : At c p s t 13 216)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 216 4 .none]
      (branch p t 216 4 306 true) ∧
    At c p s (branch p t 216 4 306 true) 13 306 := by
  let u := stage p t 216 4
  have fu := f.toSaved.nextPC 216 4
  have atPC : u.regs.get? .PC = some (plus p.entry 216) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 306 (by decide)
  have destination : plus p.entry 216 + sign_extend (m := 64) (((90)) : BitVec 13) =
      plus p.entry 306 := by
    change plus p.entry 216 + ((90) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 306) (by decide)
  have effect : (executeSite (.BTYPE ((90), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 306)) := by
    change (execute_BTYPE (90) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .bind p t = some ⟨plus p.entry 216,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 216 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded216 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 216 4 306 true .x2 (by decide) (by decide)).trans f.sp

theorem skip216 (e : Loaded c l p s) (f : At c p s t 13 216)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 216 4 .none]
      (branch p t 216 4 220 false) ∧
    At c p s (branch p t 216 4 220 false) 13 220 := by
  let u := stage p t 216 4
  have fu := f.toSaved.nextPC 216 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((90), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (90) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .bind p t = some ⟨plus p.entry 216,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 216 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded216 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 216 4 220 false .x2 (by decide) (by decide)).trans f.sp

theorem test_attach_linux {r : Report} {d : Option Word} (e : Loaded c l p s)
    (h : Positioned c p s u 212 r d) (code : Word)
    (allowed : ShellClose.Allowed .linux code) (value : u.regs.get? .x10 = some code) :
    ∃ t, Segment (engine c p env) p.ret u [cpu .bind .linuxRV p 212 2 .none,cpu .bind .linuxRV p 214 2 .none,cpu .bind .linuxRV p 216 4 .none] t ∧
      Positioned c p s t (if code.setWidth 32 ≠ 0 then 306 else 220) r d ∧ t.mem = u.mem := by
  have failed := linuxFailure allowed
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have check : zopz0zKzJ_u code (-4095) = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,← failed]
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  let v79 := update p u 212 2 .x31 (-4096)
  obtain ⟨run79,f79⟩ := step212 (env := env) e h.toAt
  let v80 := update p v79 214 2 .x31 (-4095)
  obtain ⟨run80,f80⟩ := step214 (env := env) e f79 (updateHit p u 212 2 .x31 (-4096) (by decide))
  have r9 := ((updateOther p v79 214 2 .x31 .x9 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 212 2 .x31 .x9 (-4096) (by decide) (by decide) (by decide)).trans h.ctx))
  have r18 := ((updateOther p v79 214 2 .x31 .x18 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 212 2 .x31 .x18 (-4096) (by decide) (by decide) (by decide)).trans h.input))
  have r19 := ((updateOther p v79 214 2 .x31 .x19 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 212 2 .x31 .x19 (-4096) (by decide) (by decide) (by decide)).trans h.output))
  have r10 := ((updateOther p v79 214 2 .x31 .x10 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 212 2 .x31 .x10 (-4096) (by decide) (by decide) (by decide)).trans value))
  have r31 := (updateHit p v79 214 2 .x31 (-4095) (by decide))
  have r20 (y : Word) (hy : d = some y) := ((updateOther p v79 214 2 .x31 .x20 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 212 2 .x31 .x20 (-4096) (by decide) (by decide) (by decide)).trans (h.handle y hy)))
  cases bad with
  | false =>
    rw [if_neg (of_decide_eq_false test)]
    obtain ⟨edge,after⟩ := skip216 (env := env) e f80 code r10 (-4095) r31 check
    exact ⟨_,(run79.append run80).append edge,⟨after,⟨(branchOther p v80 216 4 220 false .x9 (by decide) (by decide)).trans r9,
      (branchOther p v80 216 4 220 false .x18 (by decide) (by decide)).trans r18,
      (branchOther p v80 216 4 220 false .x19 (by decide) (by decide)).trans r19,
      (fun y hy => (branchOther p v80 216 4 220 false .x20 (by decide) (by decide)).trans (r20 y hy)),h.draft⟩⟩,rfl⟩
  | true =>
    rw [if_pos (of_decide_eq_true test)]
    obtain ⟨edge,after⟩ := take216 (env := env) e f80 code r10 (-4095) r31 check
    exact ⟨_,(run79.append run80).append edge,⟨after,⟨(branchOther p v80 216 4 306 true .x9 (by decide) (by decide)).trans r9,
      (branchOther p v80 216 4 306 true .x18 (by decide) (by decide)).trans r18,
      (branchOther p v80 216 4 306 true .x19 (by decide) (by decide)).trans r19,
      (fun y hy => (branchOther p v80 216 4 306 true .x20 (by decide) (by decide)).trans (r20 y hy)),h.draft⟩⟩,rfl⟩

theorem step240 (e : Loaded c l p s) (f : At c p s t 13 240) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 240 2 .none]
      (update p t 240 2 .x31 (-4096)) ∧
    At c p s (update p t 240 2 .x31 (-4096)) 13 242 := by
  refine regStep e f (by decide) (by decide) (decoded240 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 240 2
    change (execute_UTYPE 1048575 (r 31) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write31]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 240 (by decide)]
    rfl

theorem step242 (e : Loaded c l p s) (f : At c p s t 13 242)
    (src : t.regs.get? .x31 = some (-4096)) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 242 2 .none]
      (update p t 242 2 .x31 (-4095)) ∧
    At c p s (update p t 242 2 .x31 (-4095)) 13 244 := by
  refine regStep e f (by decide) (by decide) (decoded242 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 242 2
    have rx := read31 u (-4096) ((read_put_other _ .nextPC .x31 _ (by decide)).trans src)
    exact add_immediate 1 (r 31) (r 31) (-4096) rx (write31 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 242 (by decide)]
    rfl

theorem take244 (e : Loaded c l p s) (f : At c p s t 13 244)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 244 4 .none]
      (branch p t 244 4 306 true) ∧
    At c p s (branch p t 244 4 306 true) 13 306 := by
  let u := stage p t 244 4
  have fu := f.toSaved.nextPC 244 4
  have atPC : u.regs.get? .PC = some (plus p.entry 244) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 306 (by decide)
  have destination : plus p.entry 244 + sign_extend (m := 64) (((62)) : BitVec 13) =
      plus p.entry 306 := by
    change plus p.entry 244 + ((62) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 306) (by decide)
  have effect : (executeSite (.BTYPE ((62), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 306)) := by
    change (execute_BTYPE (62) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .bind p t = some ⟨plus p.entry 244,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 244 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded244 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 244 4 306 true .x2 (by decide) (by decide)).trans f.sp

theorem skip244 (e : Loaded c l p s) (f : At c p s t 13 244)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 244 4 .none]
      (branch p t 244 4 248 false) ∧
    At c p s (branch p t 244 4 248 false) 13 248 := by
  let u := stage p t 244 4
  have fu := f.toSaved.nextPC 244 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((62), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (62) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .bind p t = some ⟨plus p.entry 244,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 244 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded244 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 244 4 248 false .x2 (by decide) (by decide)).trans f.sp

theorem test_name_linux {r : Report} {d : Option Word} (e : Loaded c l p s)
    (h : Positioned c p s u 240 r d) (code : Word)
    (allowed : ShellClose.Allowed .linux code) (value : u.regs.get? .x10 = some code) :
    ∃ t, Segment (engine c p env) p.ret u [cpu .bind .linuxRV p 240 2 .none,cpu .bind .linuxRV p 242 2 .none,cpu .bind .linuxRV p 244 4 .none] t ∧
      Positioned c p s t (if code.setWidth 32 ≠ 0 then 306 else 248) r d ∧ t.mem = u.mem := by
  have failed := linuxFailure allowed
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have check : zopz0zKzJ_u code (-4095) = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,← failed]
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt]
    omega
  let v89 := update p u 240 2 .x31 (-4096)
  obtain ⟨run89,f89⟩ := step240 (env := env) e h.toAt
  let v90 := update p v89 242 2 .x31 (-4095)
  obtain ⟨run90,f90⟩ := step242 (env := env) e f89 (updateHit p u 240 2 .x31 (-4096) (by decide))
  have r9 := ((updateOther p v89 242 2 .x31 .x9 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 240 2 .x31 .x9 (-4096) (by decide) (by decide) (by decide)).trans h.ctx))
  have r18 := ((updateOther p v89 242 2 .x31 .x18 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 240 2 .x31 .x18 (-4096) (by decide) (by decide) (by decide)).trans h.input))
  have r19 := ((updateOther p v89 242 2 .x31 .x19 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 240 2 .x31 .x19 (-4096) (by decide) (by decide) (by decide)).trans h.output))
  have r10 := ((updateOther p v89 242 2 .x31 .x10 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 240 2 .x31 .x10 (-4096) (by decide) (by decide) (by decide)).trans value))
  have r31 := (updateHit p v89 242 2 .x31 (-4095) (by decide))
  have r20 (y : Word) (hy : d = some y) := ((updateOther p v89 242 2 .x31 .x20 (-4095) (by decide) (by decide) (by decide)).trans ((updateOther p u 240 2 .x31 .x20 (-4096) (by decide) (by decide) (by decide)).trans (h.handle y hy)))
  cases bad with
  | false =>
    rw [if_neg (of_decide_eq_false test)]
    obtain ⟨edge,after⟩ := skip244 (env := env) e f90 code r10 (-4095) r31 check
    exact ⟨_,(run89.append run90).append edge,⟨after,⟨(branchOther p v90 244 4 248 false .x9 (by decide) (by decide)).trans r9,
      (branchOther p v90 244 4 248 false .x18 (by decide) (by decide)).trans r18,
      (branchOther p v90 244 4 248 false .x19 (by decide) (by decide)).trans r19,
      (fun y hy => (branchOther p v90 244 4 248 false .x20 (by decide) (by decide)).trans (r20 y hy)),h.draft⟩⟩,rfl⟩
  | true =>
    rw [if_pos (of_decide_eq_true test)]
    obtain ⟨edge,after⟩ := take244 (env := env) e f90 code r10 (-4095) r31 check
    exact ⟨_,(run89.append run90).append edge,⟨after,⟨(branchOther p v90 244 4 306 true .x9 (by decide) (by decide)).trans r9,
      (branchOther p v90 244 4 306 true .x18 (by decide) (by decide)).trans r18,
      (branchOther p v90 244 4 306 true .x19 (by decide) (by decide)).trans r19,
      (fun y hy => (branchOther p v90 244 4 306 true .x20 (by decide) (by decide)).trans (r20 y hy)),h.draft⟩⟩,rfl⟩


end Quic.ShellUDP.Bind.RISCV64.BindProof
