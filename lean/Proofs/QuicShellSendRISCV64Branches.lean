import Proofs.QuicShellSendRISCV64Cursor
import Proofs.QuicShellSendCursor

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}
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


theorem take46 (e : Loaded c l p s) (f : At c p s t 13 46)
    (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x19 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 46 4 .none]
      (branch p t 46 4 134 true) ∧
    At c p s (branch p t 46 4 134 true) 13 134 := by
  let u := stage p t 46 4
  have fu := f.toSaved.nextPC 46 4
  have atPC : u.regs.get? .PC = some (plus p.entry 46) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 134 (by decide)
  have destination : plus p.entry 46 + sign_extend (m := 64) (((88)) : BitVec 13) =
      plus p.entry 134 := by
    change plus p.entry 46 + ((88) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 134) (by decide)
  have effect : (executeSite (.BTYPE ((88), r 19, r 18, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 134)) := by
    change (execute_BTYPE (88) (r 19) (r 18) .BGEU).run u = _
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read19 u y ((read_put_other _ .nextPC .x19 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .send p t = some ⟨plus p.entry 46,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded46 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 46 4 134 true .x2 (by decide) (by decide)).trans f.sp

theorem skip46 (e : Loaded c l p s) (f : At c p s t 13 46)
    (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x19 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 46 4 .none]
      (branch p t 46 4 50 false) ∧
    At c p s (branch p t 46 4 50 false) 13 50 := by
  let u := stage p t 46 4
  have fu := f.toSaved.nextPC 46 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((88), r 19, r 18, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (88) (r 19) (r 18) .BGEU).run u = _
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read19 u y ((read_put_other _ .nextPC .x19 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .send p t = some ⟨plus p.entry 46,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded46 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 46 4 50 false .x2 (by decide) (by decide)).trans f.sp

theorem take64 (e : Loaded c l p s) (f : At c p s t 13 64)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : (x != y) = true) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 64 4 .none]
      (branch p t 64 4 46 true) ∧
    At c p s (branch p t 64 4 46 true) 13 46 := by
  let u := stage p t 64 4
  have fu := f.toSaved.nextPC 64 4
  have atPC : u.regs.get? .PC = some (plus p.entry 64) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 46 (by decide)
  have destination : plus p.entry 64 + sign_extend (m := 64) (((-18)) : BitVec 13) =
      plus p.entry 46 := by
    change plus p.entry 64 + ((-18) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 46) (by decide)
  have effect : (executeSite (.BTYPE ((-18), r 6, r 5, .BNE))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 46)) := by
    change (execute_BTYPE (-18) (r 6) (r 5) .BNE).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .send p t = some ⟨plus p.entry 64,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 64 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded64 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 64 4 46 true .x2 (by decide) (by decide)).trans f.sp

theorem skip64 (e : Loaded c l p s) (f : At c p s t 13 64)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : (x != y) = false) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 64 4 .none]
      (branch p t 64 4 68 false) ∧
    At c p s (branch p t 64 4 68 false) 13 68 := by
  let u := stage p t 64 4
  have fu := f.toSaved.nextPC 64 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((-18), r 6, r 5, .BNE))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (-18) (r 6) (r 5) .BNE).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .send p t = some ⟨plus p.entry 64,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 64 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded64 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 64 4 68 false .x2 (by decide) (by decide)).trans f.sp

theorem take76 (e : Loaded c l p s) (f : At c p s t 13 76)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 76 4 .none]
      (branch p t 76 4 46 true) ∧
    At c p s (branch p t 76 4 46 true) 13 46 := by
  let u := stage p t 76 4
  have fu := f.toSaved.nextPC 76 4
  have atPC : u.regs.get? .PC = some (plus p.entry 76) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 46 (by decide)
  have destination : plus p.entry 76 + sign_extend (m := 64) (((-30)) : BitVec 13) =
      plus p.entry 46 := by
    change plus p.entry 76 + ((-30) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 46) (by decide)
  have effect : (executeSite (.BTYPE ((-30), r 6, r 5, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 46)) := by
    change (execute_BTYPE (-30) (r 6) (r 5) .BGEU).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .send p t = some ⟨plus p.entry 76,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 76 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded76 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 76 4 46 true .x2 (by decide) (by decide)).trans f.sp

theorem skip76 (e : Loaded c l p s) (f : At c p s t 13 76)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 76 4 .none]
      (branch p t 76 4 80 false) ∧
    At c p s (branch p t 76 4 80 false) 13 80 := by
  let u := stage p t 76 4
  have fu := f.toSaved.nextPC 76 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((-30), r 6, r 5, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (-30) (r 6) (r 5) .BGEU).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .send p t = some ⟨plus p.entry 76,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 76 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded76 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 76 4 80 false .x2 (by decide) (by decide)).trans f.sp

theorem take132 (e : Loaded c l p s) (f : At c p s t 13 132) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 132 2 .none]
      (branch p t 132 2 46 true) ∧
    At c p s (branch p t 132 2 46 true) 13 46 := by
  let u := stage p t 132 2
  have fu := f.toSaved.nextPC 132 2
  have atPC : u.regs.get? .PC = some (plus p.entry 132) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 46 (by decide)
  have destination : plus p.entry 132 + sign_extend (m := 64) ((-86) : BitVec 21) =
      plus p.entry 46 := by
    change plus p.entry 132 + (-86 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 46) (by decide)
  have effect : (executeSite (.C_J (-43))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 46)) := by
    have j := jump u _ (plus p.entry 134) (-86) atPC (read_put _ _ _)
      (by rw [destination];exact aligned) (zca e fu.stable)
    rw [destination] at j
    exact j
  have obs : observe .send p t = some ⟨plus p.entry 132,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 132 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded132 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 132 2 46 true .x2 (by decide) (by decide)).trans f.sp


theorem step134 (e : Loaded c l p s) (f : At c p s t 13 134) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 134 2 .none]
      (update p t 134 2 .x10 0) ∧
    At c p s (update p t 134 2 .x10 0) 13 136 := by
  refine regStep e f (by decide) (by decide) (decoded134 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 134 2
    exact add_immediate 0 (r 0) (r 10) 0 rfl (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 134 (by decide)]
    rfl


theorem exit_linux (e : Loaded c l p s) (h : Cursor c p s w (Send.stop w) t) :
    Executes (engine c p) p.ret t [] (Send.testPlan p .linuxRV ++ Send.finishPlan p .linuxRV)
      ((model c).Post p s w) := by
  obtain ⟨edge,ready⟩ := take46 e h.toAt _ h.here _ h.limit (by
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt])
  obtain ⟨step,f⟩ := step134 e ready
  have code := updateHit p (branch p t 46 4 134 true) 134 2 .x10 0 (by decide)
  obtain ⟨u,tail,out,back,abi,status,_⟩ := epilogue e f code
  apply ((edge.append step).append tail).thenRun (ys := [])
  exact .done back ⟨abi,⟨out.stable.resident,out.frame⟩,status⟩

theorem back_linux (e : Loaded c l p s) (next : Nat) (h : LoopState c p s w next 132 t) :
    ∃ u, Segment (engine c p) p.ret t (Send.backPlan p .linuxRV) u ∧ Cursor c p s w next u := by
  obtain ⟨edge,ready⟩ := take132 e h.toAt
  exact ⟨_,edge,ready,
    (branchOther p t 132 2 46 true .x9 (by decide) (by decide)).trans h.ctx,
    (branchOther p t 132 2 46 true .x18 (by decide) (by decide)).trans h.here,
    (branchOther p t 132 2 46 true .x19 (by decide) (by decide)).trans h.limit,h.aligned⟩

end Quic.ShellUDP.RISCV64.SendProof
