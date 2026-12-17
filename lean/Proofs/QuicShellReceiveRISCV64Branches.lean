import Proofs.QuicShellReceiveRISCV64Cursor
import Proofs.QuicShellReceiveJournal

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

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


theorem take38 (e : Loaded c l p s) (f : At c p s t 13 38)
    (x : Word) (hx : t.regs.get? .x19 = some x) (y : Word) (hy : t.regs.get? .x5 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 38 4 .none]
      (branch p t 38 4 178 true) ∧
    At c p s (branch p t 38 4 178 true) 13 178 := by
  let u := stage p t 38 4
  have fu := f.toSaved.nextPC 38 4
  have atPC : u.regs.get? .PC = some (plus p.entry 38) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 178 (by decide)
  have destination : plus p.entry 38 + sign_extend (m := 64) (((140)) : BitVec 13) =
      plus p.entry 178 := by
    change plus p.entry 38 + ((140) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 178) (by decide)
  have effect : (executeSite (.BTYPE ((140), r 5, r 19, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 178)) := by
    change (execute_BTYPE (140) (r 5) (r 19) .BGEU).run u = _
    have rx := read19 u x ((read_put_other _ .nextPC .x19 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .receive p t = some ⟨plus p.entry 38,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 38 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded38 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 38 4 178 true .x2 (by decide) (by decide)).trans f.sp

theorem skip38 (e : Loaded c l p s) (f : At c p s t 13 38)
    (x : Word) (hx : t.regs.get? .x19 = some x) (y : Word) (hy : t.regs.get? .x5 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 38 4 .none]
      (branch p t 38 4 42 false) ∧
    At c p s (branch p t 38 4 42 false) 13 42 := by
  let u := stage p t 38 4
  have fu := f.toSaved.nextPC 38 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((140), r 5, r 19, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (140) (r 5) (r 19) .BGEU).run u = _
    have rx := read19 u x ((read_put_other _ .nextPC .x19 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .receive p t = some ⟨plus p.entry 38,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 38 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded38 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 38 4 42 false .x2 (by decide) (by decide)).trans f.sp

theorem take80 (e : Loaded c l p s) (f : At c p s t 13 80)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x7 = some y)
    (test : zopz0zI_u x y = true) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 80 4 .none]
      (branch p t 80 4 178 true) ∧
    At c p s (branch p t 80 4 178 true) 13 178 := by
  let u := stage p t 80 4
  have fu := f.toSaved.nextPC 80 4
  have atPC : u.regs.get? .PC = some (plus p.entry 80) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 178 (by decide)
  have destination : plus p.entry 80 + sign_extend (m := 64) (((98)) : BitVec 13) =
      plus p.entry 178 := by
    change plus p.entry 80 + ((98) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 178) (by decide)
  have effect : (executeSite (.BTYPE ((98), r 7, r 5, .BLTU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 178)) := by
    change (execute_BTYPE (98) (r 7) (r 5) .BLTU).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read7 u y ((read_put_other _ .nextPC .x7 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .receive p t = some ⟨plus p.entry 80,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 80 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded80 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 80 4 178 true .x2 (by decide) (by decide)).trans f.sp

theorem skip80 (e : Loaded c l p s) (f : At c p s t 13 80)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x7 = some y)
    (test : zopz0zI_u x y = false) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 80 4 .none]
      (branch p t 80 4 84 false) ∧
    At c p s (branch p t 80 4 84 false) 13 84 := by
  let u := stage p t 80 4
  have fu := f.toSaved.nextPC 80 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((98), r 7, r 5, .BLTU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (98) (r 7) (r 5) .BLTU).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read7 u y ((read_put_other _ .nextPC .x7 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .receive p t = some ⟨plus p.entry 80,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 80 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded80 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 80 4 84 false .x2 (by decide) (by decide)).trans f.sp

theorem take122 (e : Loaded c l p s) (f : At c p s t 13 122)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 122 4 .none]
      (branch p t 122 4 174 true) ∧
    At c p s (branch p t 122 4 174 true) 13 174 := by
  let u := stage p t 122 4
  have fu := f.toSaved.nextPC 122 4
  have atPC : u.regs.get? .PC = some (plus p.entry 122) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 174 (by decide)
  have destination : plus p.entry 122 + sign_extend (m := 64) (((52)) : BitVec 13) =
      plus p.entry 174 := by
    change plus p.entry 122 + ((52) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 174) (by decide)
  have effect : (executeSite (.BTYPE ((52), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 174)) := by
    change (execute_BTYPE (52) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .receive p t = some ⟨plus p.entry 122,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 122 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded122 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 122 4 174 true .x2 (by decide) (by decide)).trans f.sp

theorem skip122 (e : Loaded c l p s) (f : At c p s t 13 122)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 122 4 .none]
      (branch p t 122 4 126 false) ∧
    At c p s (branch p t 122 4 126 false) 13 126 := by
  let u := stage p t 122 4
  have fu := f.toSaved.nextPC 122 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((52), r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (52) (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .receive p t = some ⟨plus p.entry 122,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 122 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded122 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 122 4 126 false .x2 (by decide) (by decide)).trans f.sp

theorem take172 (e : Loaded c l p s) (f : At c p s t 13 172) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 172 2 .none]
      (branch p t 172 2 56 true) ∧
    At c p s (branch p t 172 2 56 true) 13 56 := by
  let u := stage p t 172 2
  have fu := f.toSaved.nextPC 172 2
  have atPC : u.regs.get? .PC = some (plus p.entry 172) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 56 (by decide)
  have destination : plus p.entry 172 + sign_extend (m := 64) ((-116) : BitVec 21) =
      plus p.entry 56 := by
    change plus p.entry 172 + (-116 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 56) (by decide)
  have effect : (executeSite (.C_J (-58))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 56)) := by
    have j := jump u _ (plus p.entry 174) (-116) atPC (read_put _ _ _)
      (by rw [destination];exact aligned) (zca e fu.stable)
    rw [destination] at j
    exact j
  have obs : observe .receive p t = some ⟨plus p.entry 172,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 172 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded172 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 172 2 56 true .x2 (by decide) (by decide)).trans f.sp


theorem take176 (e : Loaded c l p s) (f : At c p s t 13 176) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 176 2 .none]
      (branch p t 176 2 34 true) ∧
    At c p s (branch p t 176 2 34 true) 13 34 := by
  let u := stage p t 176 2
  have fu := f.toSaved.nextPC 176 2
  have atPC : u.regs.get? .PC = some (plus p.entry 176) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 34 (by decide)
  have destination : plus p.entry 176 + sign_extend (m := 64) ((-142) : BitVec 21) =
      plus p.entry 34 := by
    change plus p.entry 176 + (-142 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 34) (by decide)
  have effect : (executeSite (.C_J (-71))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 34)) := by
    have j := jump u _ (plus p.entry 178) (-142) atPC (read_put _ _ _)
      (by rw [destination];exact aligned) (zca e fu.stable)
    rw [destination] at j
    exact j
  have obs : observe .receive p t = some ⟨plus p.entry 176,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 176 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded176 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 176 2 34 true .x2 (by decide) (by decide)).trans f.sp


theorem step178 (e : Loaded c l p s) (f : At c p s t 13 178) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 178 2 .none]
      (update p t 178 2 .x10 0) ∧
    At c p s (update p t 178 2 .x10 0) 13 180 := by
  refine regStep e f (by decide) (by decide) (decoded178 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 178 2
    exact add_immediate 0 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 178 (by decide)]
    rfl



end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
