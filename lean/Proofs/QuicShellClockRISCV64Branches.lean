import Proofs.QuicShellClockRISCV64Steps
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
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

theorem take46 (e : Loaded c l p s) (f : At c p s t 13 46)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 46 4 .none]
      (branch p t 46 4 152 true) ∧
    At c p s (branch p t 46 4 152 true) 13 152 := by
  let u := stage p t 46 4
  have fu := f.toSaved.nextPC 46 4
  have atPC : u.regs.get? .PC = some (plus p.entry 46) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 152 (by decide)
  have destination : plus p.entry 46 + sign_extend (m := 64) ((106) : BitVec 13) =
      plus p.entry 152 := by
    change plus p.entry 46 + (106 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 152) (by decide)
  have effect : (executeSite (.BTYPE (106, r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 152)) := by
    change (execute_BTYPE 106 (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .clock p t = some ⟨plus p.entry 46,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded46 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 46 4 152 true .x2 (by decide) (by decide)).trans f.sp

theorem skip46 (e : Loaded c l p s) (f : At c p s t 13 46)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 46 4 .none]
      (branch p t 46 4 50 false) ∧
    At c p s (branch p t 46 4 50 false) 13 50 := by
  let u := stage p t 46 4
  have fu := f.toSaved.nextPC 46 4
  have fv := fu
  have effect : (executeSite (.BTYPE (106, r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 106 (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .clock p t = some ⟨plus p.entry 46,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded46 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 46 4 50 false .x2 (by decide) (by decide)).trans f.sp

theorem take96 (e : Loaded c l p s) (f : At c p s t 13 96)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 96 4 .none]
      (branch p t 96 4 152 true) ∧
    At c p s (branch p t 96 4 152 true) 13 152 := by
  let u := stage p t 96 4
  have fu := f.toSaved.nextPC 96 4
  have atPC : u.regs.get? .PC = some (plus p.entry 96) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 152 (by decide)
  have destination : plus p.entry 96 + sign_extend (m := 64) ((56) : BitVec 13) =
      plus p.entry 152 := by
    change plus p.entry 96 + (56 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 152) (by decide)
  have effect : (executeSite (.BTYPE (56, r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 152)) := by
    change (execute_BTYPE 56 (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .clock p t = some ⟨plus p.entry 96,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 96 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded96 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 96 4 152 true .x2 (by decide) (by decide)).trans f.sp

theorem skip96 (e : Loaded c l p s) (f : At c p s t 13 96)
    (x : Word) (hx : t.regs.get? .x10 = some x) (y : Word) (hy : t.regs.get? .x31 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 96 4 .none]
      (branch p t 96 4 100 false) ∧
    At c p s (branch p t 96 4 100 false) 13 100 := by
  let u := stage p t 96 4
  have fu := f.toSaved.nextPC 96 4
  have fv := fu
  have effect : (executeSite (.BTYPE (56, r 31, r 10, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 56 (r 31) (r 10) .BGEU).run u = _
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans hx)
    have ry := read31 u y ((read_put_other _ .nextPC .x31 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .clock p t = some ⟨plus p.entry 96,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 96 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded96 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 96 4 100 false .x2 (by decide) (by decide)).trans f.sp

theorem take112 (e : Loaded c l p s) (f : At c p s t 13 112)
    (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x5 = some y)
    (test : zopz0zKzJ_u x y = true) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 112 4 .none]
      (branch p t 112 4 148 true) ∧
    At c p s (branch p t 112 4 148 true) 13 148 := by
  let u := stage p t 112 4
  have fu := f.toSaved.nextPC 112 4
  have atPC : u.regs.get? .PC = some (plus p.entry 112) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 148 (by decide)
  have destination : plus p.entry 112 + sign_extend (m := 64) ((36) : BitVec 13) =
      plus p.entry 148 := by
    change plus p.entry 112 + (36 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 148) (by decide)
  have effect : (executeSite (.BTYPE (36, r 5, r 18, .BGEU))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 148)) := by
    change (execute_BTYPE 36 (r 5) (r 18) .BGEU).run u = _
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .clock p t = some ⟨plus p.entry 112,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 112 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded112 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 112 4 148 true .x2 (by decide) (by decide)).trans f.sp

theorem skip112 (e : Loaded c l p s) (f : At c p s t 13 112)
    (x : Word) (hx : t.regs.get? .x18 = some x) (y : Word) (hy : t.regs.get? .x5 = some y)
    (test : zopz0zKzJ_u x y = false) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 112 4 .none]
      (branch p t 112 4 116 false) ∧
    At c p s (branch p t 112 4 116 false) 13 116 := by
  let u := stage p t 112 4
  have fu := f.toSaved.nextPC 112 4
  have fv := fu
  have effect : (executeSite (.BTYPE (36, r 5, r 18, .BGEU))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 36 (r 5) (r 18) .BGEU).run u = _
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .clock p t = some ⟨plus p.entry 112,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 112 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded112 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 112 4 116 false .x2 (by decide) (by decide)).trans f.sp

theorem take140 (e : Loaded c l p s) (f : At c p s t 13 140) (y : Word) (hy : t.regs.get? .x10 = some y)
    (test : zopz0zKzJ_s 0#64 y = true) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 140 4 .none]
      (branch p t 140 4 152 true) ∧
    At c p s (branch p t 140 4 152 true) 13 152 := by
  let u := stage p t 140 4
  have fu := f.toSaved.nextPC 140 4
  have atPC : u.regs.get? .PC = some (plus p.entry 140) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 152 (by decide)
  have destination : plus p.entry 140 + sign_extend (m := 64) ((12) : BitVec 13) =
      plus p.entry 152 := by
    change plus p.entry 140 + (12 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 152) (by decide)
  have effect : (executeSite (.BTYPE (12, r 10, r 0, .BGE))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 152)) := by
    change (execute_BTYPE 12 (r 10) (r 0) .BGE).run u = _
    have rx : (rX_bits (r 0)).run u = .ok 0#64 u := rfl
    have ry := read10 u y ((read_put_other _ .nextPC .x10 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
    rw [run_read u .PC _ atPC]
    simp only [run_bind,run_pure,destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .clock p t = some ⟨plus p.entry 140,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 140 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded140 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 140 4 152 true .x2 (by decide) (by decide)).trans f.sp

theorem skip140 (e : Loaded c l p s) (f : At c p s t 13 140) (y : Word) (hy : t.regs.get? .x10 = some y)
    (test : zopz0zKzJ_s 0#64 y = false) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 140 4 .none]
      (branch p t 140 4 144 false) ∧
    At c p s (branch p t 140 4 144 false) 13 144 := by
  let u := stage p t 140 4
  have fu := f.toSaved.nextPC 140 4
  have fv := fu
  have effect : (executeSite (.BTYPE (12, r 10, r 0, .BGE))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE 12 (r 10) (r 0) .BGE).run u = _
    have rx : (rX_bits (r 0)).run u = .ok 0#64 u := rfl
    have ry := read10 u y ((read_put_other _ .nextPC .x10 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,test,↓reduceIte,Bool.false_eq_true,RETIRE_SUCCESS]
  have obs : observe .clock p t = some ⟨plus p.entry 140,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 140 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded140 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 140 4 144 false .x2 (by decide) (by decide)).trans f.sp

theorem take146 (e : Loaded c l p s) (f : At c p s t 13 146) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 146 2 .none]
      (branch p t 146 2 108 true) ∧
    At c p s (branch p t 146 2 108 true) 13 108 := by
  let u := stage p t 146 2
  have fu := f.toSaved.nextPC 146 2
  have atPC : u.regs.get? .PC = some (plus p.entry 146) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 108 (by decide)
  have destination : plus p.entry 146 + sign_extend (m := 64) ((-38) : BitVec 21) =
      plus p.entry 108 := by
    change plus p.entry 146 + (-38 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 108) (by decide)
  have effect : (executeSite (.C_J (-19))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 108)) := by
    have j := jump u _ (plus p.entry 148) (-38) atPC (read_put _ _ _)
      (by rw [destination];exact aligned) (zca e fu.stable)
    rw [destination] at j
    exact j
  have obs : observe .clock p t = some ⟨plus p.entry 146,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 146 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded146 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 146 2 108 true .x2 (by decide) (by decide)).trans f.sp

theorem take150 (e : Loaded c l p s) (f : At c p s t 13 150) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 150 2 .none]
      (branch p t 150 2 154 true) ∧
    At c p s (branch p t 150 2 154 true) 13 154 := by
  let u := stage p t 150 2
  have fu := f.toSaved.nextPC 150 2
  have atPC : u.regs.get? .PC = some (plus p.entry 150) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 154 (by decide)
  have destination : plus p.entry 150 + sign_extend (m := 64) ((4) : BitVec 21) =
      plus p.entry 154 := by
    change plus p.entry 150 + (4 : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 154) (by decide)
  have effect : (executeSite (.C_J (2))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 154)) := by
    have j := jump u _ (plus p.entry 152) (4) atPC (read_put _ _ _)
      (by rw [destination];exact aligned) (zca e fu.stable)
    rw [destination] at j
    exact j
  have obs : observe .clock p t = some ⟨plus p.entry 150,2,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 150 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded150 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 150 2 154 true .x2 (by decide) (by decide)).trans f.sp

end Quic.ShellTime.RISCV64.ClockProof
