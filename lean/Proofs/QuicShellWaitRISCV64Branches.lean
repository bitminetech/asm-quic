import Proofs.QuicShellWaitRISCV64Steps
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}



theorem jump (s : RAMMachine) (pc next : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc+sign_extend (m := 64) imm)) := by
  have edge := permit_jump s _ aligned compressed
  have zeroWrite (q : RAMMachine) : (wX_bits (r 0) next).run q = .ok () q := rfl
  simp only [execute_JAL, run_bind, run_pure, run_read _ .PC _ atPC,
    show (get_next_pc ()).run s = .ok next s from run_read _ .nextPC _ atNext, edge, zeroWrite]

def branch (p : Key) (t : RAMMachine) (off w dst : Nat) (taken : Bool) :=
  let a := stage p t off w
  put (if taken then put a .nextPC (plus p.entry dst) else a) .PC (plus p.entry dst)

theorem branchOther (p : Key) (t : RAMMachine) (off w dst : Nat) (taken : Bool)
    (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) :
    (branch p t off w dst taken).regs.get? reg = t.regs.get? reg := by
  cases taken <;> simp [branch,stage,read_put_other,hp,hn]

theorem branchMemory (p : Key) (t : RAMMachine) (off w dst : Nat) (taken : Bool) :
    (branch p t off w dst taken).mem = t.mem := by
  cases taken <;> rfl


private abbrev cr : BitVec 3 → cregidx := .Cregidx

theorem take46 (e : Loaded c l p s) (f : At c p s t 13 46)
    (x : Word) (hx : t.regs.get? .x10 = some x)
    (test : (x != (0 : Word)) = true) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 46 2 .none]
      (branch p t 46 2 180 true) ∧
    At c p s (branch p t 46 2 180 true) 13 180 := by
  let u := stage p t 46 2
  have fu := f.toSaved.nextPC 46 2
  have atPC : u.regs.get? .PC = some (plus p.entry 46) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 180 (by decide)
  have destination : plus p.entry 46 + sign_extend (m := 64) ((134) : BitVec 13) =
      plus p.entry 180 := by
    change plus p.entry 46 + (134 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 180) (by decide)
  have effect : (executeSite (.C_BNEZ (67, cr 2))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 180)) := by
    change (execute_BTYPE 134 (r 0) (r 10) .BNE).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry : (rX_bits (r 0)).run u = .ok 0 u := rfl
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .wait p t = some ⟨plus p.entry 46,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded46 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 46 2 180 true .x2 (by decide) (by decide)).trans f.sp

theorem skip46 (e : Loaded c l p s) (f : At c p s t 13 46)
    (x : Word) (hx : t.regs.get? .x10 = some x)
    (test : (x != (0 : Word)) = false) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 46 2 .none]
      (branch p t 46 2 48 false) ∧
    At c p s (branch p t 46 2 48 false) 13 48 := by
  let u := stage p t 46 2
  have fu := f.toSaved.nextPC 46 2
  have fv := fu
  have effect : (executeSite (.C_BNEZ (67, cr 2))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 134 (r 0) (r 10) .BNE).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry : (rX_bits (r 0)).run u = .ok 0 u := rfl
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .wait p t = some ⟨plus p.entry 46,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded46 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 46 2 48 false .x2 (by decide) (by decide)).trans f.sp

theorem take78 (e : Loaded c l p s) (f : At c p s t 13 78)
    (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x5 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 78 4 .none]
      (branch p t 78 4 84 true) ∧
    At c p s (branch p t 78 4 84 true) 13 84 := by
  let u := stage p t 78 4
  have fu := f.toSaved.nextPC 78 4
  have atPC : u.regs.get? .PC = some (plus p.entry 78) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 84 (by decide)
  have destination : plus p.entry 78 + sign_extend (m := 64) ((6) : BitVec 13) =
      plus p.entry 84 := by
    change plus p.entry 78 + (6 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 84) (by decide)
  have effect : (executeSite (.BTYPE (6, r 5, r 18, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 84)) := by
    change (execute_BTYPE 6 (r 5) (r 18) .BGEU).run u = _
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .wait p t = some ⟨plus p.entry 78,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 78 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded78 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 78 4 84 true .x2 (by decide) (by decide)).trans f.sp

theorem skip78 (e : Loaded c l p s) (f : At c p s t 13 78)
    (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x5 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 78 4 .none]
      (branch p t 78 4 82 false) ∧
    At c p s (branch p t 78 4 82 false) 13 82 := by
  let u := stage p t 78 4
  have fu := f.toSaved.nextPC 78 4
  have fv := fu
  have effect : (executeSite (.BTYPE (6, r 5, r 18, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 6 (r 5) (r 18) .BGEU).run u = _
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .wait p t = some ⟨plus p.entry 78,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 78 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded78 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 78 4 82 false .x2 (by decide) (by decide)).trans f.sp

theorem take92 (e : Loaded c l p s) (f : At c p s t 13 92)
    (x : Word) (hx : t.regs.get? .x29 = some x) (y : Word) (hy : t.regs.get? .x30 = some y)
    (test : zopz0zI_u x y = true) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 92 4 .none]
      (branch p t 92 4 98 true) ∧
    At c p s (branch p t 92 4 98 true) 13 98 := by
  let u := stage p t 92 4
  have fu := f.toSaved.nextPC 92 4
  have atPC : u.regs.get? .PC = some (plus p.entry 92) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 98 (by decide)
  have destination : plus p.entry 92 + sign_extend (m := 64) ((6) : BitVec 13) =
      plus p.entry 98 := by
    change plus p.entry 92 + (6 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 98) (by decide)
  have effect : (executeSite (.BTYPE (6, r 30, r 29, .BLTU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 98)) := by
    change (execute_BTYPE 6 (r 30) (r 29) .BLTU).run u = _
    have rx := read29 u x ((read_put_other _ .nextPC .x29 _ (by decide)).trans hx)
    have ry := read30 u y ((read_put_other _ .nextPC .x30 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .wait p t = some ⟨plus p.entry 92,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 92 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded92 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 92 4 98 true .x2 (by decide) (by decide)).trans f.sp

theorem skip92 (e : Loaded c l p s) (f : At c p s t 13 92)
    (x : Word) (hx : t.regs.get? .x29 = some x) (y : Word) (hy : t.regs.get? .x30 = some y)
    (test : zopz0zI_u x y = false) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 92 4 .none]
      (branch p t 92 4 96 false) ∧
    At c p s (branch p t 92 4 96 false) 13 96 := by
  let u := stage p t 92 4
  have fu := f.toSaved.nextPC 92 4
  have fv := fu
  have effect : (executeSite (.BTYPE (6, r 30, r 29, .BLTU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 6 (r 30) (r 29) .BLTU).run u = _
    have rx := read29 u x ((read_put_other _ .nextPC .x29 _ (by decide)).trans hx)
    have ry := read30 u y ((read_put_other _ .nextPC .x30 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .wait p t = some ⟨plus p.entry 92,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 92 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded92 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 92 4 96 false .x2 (by decide) (by decide)).trans f.sp

theorem take120 (e : Loaded c l p s) (f : At c p s t 13 120)
    (x : Word) (hx : t.regs.get? .x20 = some x) (y : Word) (hy : t.regs.get? .x19 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 120 4 .none]
      (branch p t 120 4 162 true) ∧
    At c p s (branch p t 120 4 162 true) 13 162 := by
  let u := stage p t 120 4
  have fu := f.toSaved.nextPC 120 4
  have atPC : u.regs.get? .PC = some (plus p.entry 120) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 162 (by decide)
  have destination : plus p.entry 120 + sign_extend (m := 64) ((42) : BitVec 13) =
      plus p.entry 162 := by
    change plus p.entry 120 + (42 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 162) (by decide)
  have effect : (executeSite (.BTYPE (42, r 19, r 20, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 162)) := by
    change (execute_BTYPE 42 (r 19) (r 20) .BGEU).run u = _
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have ry := read19 u y ((read_put_other _ .nextPC .x19 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .wait p t = some ⟨plus p.entry 120,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 120 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded120 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 120 4 162 true .x2 (by decide) (by decide)).trans f.sp

theorem skip120 (e : Loaded c l p s) (f : At c p s t 13 120)
    (x : Word) (hx : t.regs.get? .x20 = some x) (y : Word) (hy : t.regs.get? .x19 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 120 4 .none]
      (branch p t 120 4 124 false) ∧
    At c p s (branch p t 120 4 124 false) 13 124 := by
  let u := stage p t 120 4
  have fu := f.toSaved.nextPC 120 4
  have fv := fu
  have effect : (executeSite (.BTYPE (42, r 19, r 20, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 42 (r 19) (r 20) .BGEU).run u = _
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans hx)
    have ry := read19 u y ((read_put_other _ .nextPC .x19 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .wait p t = some ⟨plus p.entry 120,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 120 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded120 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 120 4 124 false .x2 (by decide) (by decide)).trans f.sp

theorem take160 (e : Loaded c l p s) (f : At c p s t 13 160) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 160 2 .none]
      (branch p t 160 2 120 true) ∧
    At c p s (branch p t 160 2 120 true) 13 120 := by
  let u := stage p t 160 2
  have fu := f.toSaved.nextPC 160 2
  have atPC : u.regs.get? .PC = some (plus p.entry 160) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 120 (by decide)
  have destination : plus p.entry 160 + sign_extend (m := 64) ((-40) : BitVec 21) =
      plus p.entry 120 := by
    change plus p.entry 160 + (-40 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 120) (by decide)
  have effect : (executeSite (.C_J (-20))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 120)) := by
    have j := jump u _ (plus p.entry 162) (-40) atPC (read_put _ _ _)
      (by rw [destination];exact aligned) (zca e fu.stable)
    rw [destination] at j
    exact j
  have obs : observe .wait p t = some ⟨plus p.entry 160,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 160 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded160 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 160 2 120 true .x2 (by decide) (by decide)).trans f.sp


theorem exit_linux (e : Loaded c l p s) (h : At c p s t 13 180) :
    Executes (engine c p) p.ret t [] (Wait.finishPath .linuxRV p)
      (Wait.Exit (model c) p s) := by
  obtain ⟨step,f⟩ := step180 e h
  have code := updateHit p t 180 2 .x10 0 (by decide)
  obtain ⟨u,tail,out,back,abi,status,_⟩ := epilogue e f code
  apply (step.append tail).thenRun (ys := [])
  exact .done back ⟨abi,⟨out.stable.resident,out.frame⟩,status⟩

end Quic.ShellTime.RISCV64.WaitProof
