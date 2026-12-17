import Proofs.QuicShellBindRISCV64Kernel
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


open Quic.ShellSockaddr.RISCV64 (read)
open Quic.ShellBind (Report)
variable {r : Report}

theorem familyAt (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w) :
    mappedBytes c.mapping p.input 8 = BitVec.ofNat 64 w.address.family.portableCode := by
  have each (i : Nat) (hi : i < 8) :
      c.mapping.byteAt (plus p.input i) = read s (plus (c.physical p.input) i) := by
    have hit := offset_in e.geometry.request (inside_offset e.geometry.request
      (d := 0) (w := 8) (show 0+8 ≤ 32 by decide) (by decide)) hi
    have inReq : p.request.Contains (plus p.input i) := by simpa [Key.request,plus] using hit
    rw [← e.inputMap _ (by omega)]
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [(e.inputBacking _ inReq).2];rfl
  have first : c.mapping.byteAt p.input = read s (c.physical p.input) := by
    simpa [plus] using each 0 (by decide)
  refine Eq.trans ?_ (show word s (c.physical p.input) = _ from Option.some.inj input.family)
  simp only [mappedBytes,word,BitVec.add_assoc,BitVec.reduceAdd]
  erw [each 7 (by decide),each 6 (by decide),each 5 (by decide),each 4 (by decide),
    each 3 (by decide),each 2 (by decide),each 1 (by decide),first]
  rfl

theorem step68 (e : Loaded c l p s) (f : At c p s t 13 68)
    (src : t.regs.get? .x18 = some p.input) (value : Word)
    (val : mappedBytes c.mapping p.input 8 = value) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 68 4 (.request 0 8)]
      (update p t 68 4 .x5 value) ∧
    At c p s (update p t 68 4 .x5 value) 13 72 := by
  refine regStep e f (by decide) (by decide) (decoded68 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 68 4
    have fu := f.toSaved.nextPC 68 4
    have src' := read18 u _ ((read_put_other _ .nextPC .x18 _ (by decide)).trans src)
    change (execute_LOAD 0 (r 18) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 18) (0#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.inputRead u fu.stable 0 (by decide) (by decide)
      rw [← val,BitVec.add_zero]
      simpa [plus] using grant
    · rw [BitVec.add_zero];exact e.geometry.requestAlign
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 68 (by decide)]
    change (do let x ← t.regs.get? .x18
               pure (⟨plus p.entry 68,4,[(.read,x+0,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus]

theorem step72 (e : Loaded c l p s) (f : At c p s t 13 72) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 72 2 .none]
      (update p t 72 2 .x10 2) ∧
    At c p s (update p t 72 2 .x10 2) 13 74 := by
  refine regStep e f (by decide) (by decide) (decoded72 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 72 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 2 (r 0) (r 10) 0 zero (write10 u 2)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 72 (by decide)]
    rfl

theorem step74 (e : Loaded c l p s) (f : At c p s t 13 74) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 74 2 .none]
      (update p t 74 2 .x6 6) ∧
    At c p s (update p t 74 2 .x6 6) 13 76 := by
  refine regStep e f (by decide) (by decide) (decoded74 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 74 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 6 (r 0) (r 6) 0 zero (write6 u 6)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 74 (by decide)]
    rfl

theorem step80 (e : Loaded c l p s) (f : At c p s t 13 80) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 80 2 .none]
      (update p t 80 2 .x10 10) ∧
    At c p s (update p t 80 2 .x10 10) 13 82 := by
  refine regStep e f (by decide) (by decide) (decoded80 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 80 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 10 (r 0) (r 10) 0 zero (write10 u 10)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 80 (by decide)]
    rfl

theorem step90 (e : Loaded c l p s) (f : At c p s t 13 90) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 90 2 .none]
      (update p t 90 2 .x12 0) ∧
    At c p s (update p t 90 2 .x12 0) 13 92 := by
  refine regStep e f (by decide) (by decide) (decoded90 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 90 2
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 0 (r 0) (r 12) 0 zero (write12 u 0)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 90 (by decide)]
    rfl

theorem step92 (e : Loaded c l p s) (f : At c p s t 13 92) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 92 4 .none]
      (update p t 92 4 .x17 198) ∧
    At c p s (update p t 92 4 .x17 198) 13 96 := by
  refine regStep e f (by decide) (by decide) (decoded92 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 92 4
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    exact add_immediate 198 (r 0) (r 17) 0 zero (write17 u 198)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 92 (by decide)]
    rfl

theorem step82 (e : Loaded c l p s) (f : At c p s t 13 82) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 82 4 .none]
      (update p t 82 4 .x11 528384) ∧
    At c p s (update p t 82 4 .x11 528384) 13 86 := by
  refine regStep e f (by decide) (by decide) (decoded82 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 82 4
    change (execute_UTYPE 129 (r 11) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write11]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 82 (by decide)]
    rfl

theorem step86 (e : Loaded c l p s) (f : At c p s t 13 86)
    (known : t.regs.get? .x11 = some 528384) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 86 4 .none]
      (update p t 86 4 .x11 526338) ∧
    At c p s (update p t 86 4 .x11 526338) 13 90 := by
  refine regStep e f (by decide) (by decide) (decoded86 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 86 4
    have src := read11 u _ ((read_put_other _ .nextPC .x11 _ (by decide)).trans known)
    exact add_immediate 2050 (r 11) (r 11) 528384 src (write11 u 526338)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 86 (by decide)]
    rfl

theorem take76 (e : Loaded c l p s) (f : At c p s t 13 76)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : x ≠ y) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 76 4 .none]
      (branch p t 76 4 82 true) ∧
    At c p s (branch p t 76 4 82 true) 13 82 := by
  let u := stage p t 76 4
  have fu := f.toSaved.nextPC 76 4
  have atPC : u.regs.get? .PC = some (plus p.entry 76) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have aligned := e.alignedCode 82 (by decide)
  have destination : plus p.entry 76 + sign_extend (m := 64) (((6)) : BitVec 13) =
      plus p.entry 82 := by
    change plus p.entry 76 + ((6) : Address) = _
    simp [plus,BitVec.add_assoc]
  have fv := fu.putReg .nextPC (plus p.entry 82) (by decide)
  have effect : (executeSite (.BTYPE ((6), r 6, r 5, .BNE))).run u =
      .ok (.Retire_Success ()) (put u .nextPC (plus p.entry 82)) := by
    change (execute_BTYPE (6) (r 6) (r 5) .BNE).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,RETIRE_SUCCESS]
    simp [test]
    rw [run_read u .PC _ atPC]
    change (jump_to (plus p.entry 76 + sign_extend (m := 64) (6#13))).run u = _
    erw [destination]
    exact permit_jump u _ aligned (zca e fu.stable)
  have obs : observe .bind p t = some ⟨plus p.entry 76,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 76 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded76 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 76 4 82 true .x2 (by decide) (by decide)).trans f.sp

theorem skip76 (e : Loaded c l p s) (f : At c p s t 13 76)
    (x : Word) (hx : t.regs.get? .x5 = some x) (y : Word) (hy : t.regs.get? .x6 = some y)
    (test : x = y) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 76 4 .none]
      (branch p t 76 4 80 false) ∧
    At c p s (branch p t 76 4 80 false) 13 80 := by
  let u := stage p t 76 4
  have fu := f.toSaved.nextPC 76 4
  have fv := fu
  have effect : (executeSite (.BTYPE ((6), r 6, r 5, .BNE))).run u =
      .ok (.Retire_Success ()) u := by
    change (execute_BTYPE (6) (r 6) (r 5) .BNE).run u = _
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    simp only [execute_BTYPE,run_bind,rx,ry,run_pure,RETIRE_SUCCESS]
    simp [test]
  have obs : observe .bind p t = some ⟨plus p.entry 76,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 76 (by decide)]
    rfl
  refine ⟨cpuStep e (by decide) f.pc (by decide) obs
    (retireAt e f.stable f.pc (by decide) (decoded76 e f) effect (read_put _ _ _)) (.nil _),
    fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (branchOther p t 76 4 80 false .x2 (by decide) (by decide)).trans f.sp


open Quic.ShellSockaddr (Family nativeFamily)

def choose (p : Key) (f : Family) : List Action :=
  [cpu .bind .linuxRV p 68 4 (.request 0 8),cpu .bind .linuxRV p 72 2 .none,
   cpu .bind .linuxRV p 74 2 .none,cpu .bind .linuxRV p 76 4 .none] ++
  if f = .ipv4 then [] else [cpu .bind .linuxRV p 80 2 .none]

theorem chooseFamily (e : Loaded c l p s) (h : Positioned c p s u 68 r none)
    (input : Inputs .linux ((model c).reader s) p w) :
    ∃ t, Segment (engine c p env) p.ret u (choose p w.address.family) t ∧
      Positioned c p s t 82 r none ∧
      t.regs.get? .x10 = some (BitVec.ofNat 64 (nativeFamily .linux w.address.family)) := by
  let code := BitVec.ofNat 64 w.address.family.portableCode
  let v27 := update p u 68 4 .x5 code
  obtain ⟨run27,f27⟩ := step68 (env := env) e h.toAt h.input code (familyAt e input)
  let v28 := update p v27 72 2 .x10 2
  obtain ⟨run28,f28⟩ := step72 (env := env) e f27
  let v29 := update p v28 74 2 .x6 6
  obtain ⟨run29,f29⟩ := step74 (env := env) e f28
  have r9 := ((updateOther p v28 74 2 .x6 .x9 6 (by decide) (by decide) (by decide)).trans ((updateOther p v27 72 2 .x10 .x9 2 (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x9 code (by decide) (by decide) (by decide)).trans h.ctx)))
  have r18 := ((updateOther p v28 74 2 .x6 .x18 6 (by decide) (by decide) (by decide)).trans ((updateOther p v27 72 2 .x10 .x18 2 (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x18 code (by decide) (by decide) (by decide)).trans h.input)))
  have r19 := ((updateOther p v28 74 2 .x6 .x19 6 (by decide) (by decide) (by decide)).trans ((updateOther p v27 72 2 .x10 .x19 2 (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x19 code (by decide) (by decide) (by decide)).trans h.output)))
  have r5 := ((updateOther p v28 74 2 .x6 .x5 6 (by decide) (by decide) (by decide)).trans ((updateOther p v27 72 2 .x10 .x5 2 (by decide) (by decide) (by decide)).trans (updateHit p u 68 4 .x5 code (by decide))))
  have r10 := ((updateOther p v28 74 2 .x6 .x10 6 (by decide) (by decide) (by decide)).trans (updateHit p v27 72 2 .x10 2 (by decide)))
  have r6 := (updateHit p v28 74 2 .x6 6 (by decide))
  cases fam : w.address.family with
  | ipv4 =>
    have test : code ≠ 6 := by unfold code;rw [fam];decide
    let b := branch p v29 76 4 82 true
    obtain ⟨br,fb⟩ := take76 (env := env) e f29 code r5 6 r6 test
    exact ⟨_,((run27.append run28).append run29).append br,⟨fb,⟨((branchOther p v29 76 4 82 true .x9 (by decide) (by decide)).trans r9),
      ((branchOther p v29 76 4 82 true .x18 (by decide) (by decide)).trans r18),
      ((branchOther p v29 76 4 82 true .x19 (by decide) (by decide)).trans r19),
      (fun _ he => by cases he),h.draft⟩⟩,((branchOther p v29 76 4 82 true .x10 (by decide) (by decide)).trans r10)⟩
  | ipv6 =>
    have test : code = 6 := by unfold code;rw [fam];decide
    let b := branch p v29 76 4 80 false
    obtain ⟨br,fb⟩ := skip76 (env := env) e f29 code r5 6 r6 test
    obtain ⟨li,after⟩ := step80 (env := env) e fb
    exact ⟨_,((run27.append run28).append run29).append (br.append li),⟨after,⟨((updateOther p b 80 2 .x10 .x9 10 (by decide) (by decide) (by decide)).trans ((branchOther p v29 76 4 80 false .x9 (by decide) (by decide)).trans r9)),
      ((updateOther p b 80 2 .x10 .x18 10 (by decide) (by decide) (by decide)).trans ((branchOther p v29 76 4 80 false .x18 (by decide) (by decide)).trans r18)),
      ((updateOther p b 80 2 .x10 .x19 10 (by decide) (by decide) (by decide)).trans ((branchOther p v29 76 4 80 false .x19 (by decide) (by decide)).trans r19)),
      (fun _ he => by cases he),h.draft⟩⟩,(updateHit p b 80 2 .x10 10 (by decide))⟩

theorem socketArgs_linux (e : Loaded c l p s) (h : Positioned c p s u 68 r none)
    (input : Inputs .linux ((model c).reader s) p w) :
    ∃ t, Segment (engine c p env) p.ret u (choose p w.address.family ++
        [cpu .bind .linuxRV p 82 4 .none,cpu .bind .linuxRV p 86 4 .none,
         cpu .bind .linuxRV p 90 2 .none,cpu .bind .linuxRV p 92 4 .none]) t ∧
      Positioned c p s t 96 r none ∧
      Ready c p t .kernel (.provider (ShellBind.socket .linux w.address.family)) := by
  obtain ⟨a,first,ha,domain⟩ := chooseFamily (env := env) e h input
  let v32 := update p a 82 4 .x11 528384
  obtain ⟨run32,f32⟩ := step82 (env := env) e ha.toAt
  let v33 := update p v32 86 4 .x11 526338
  obtain ⟨run33,f33⟩ := step86 (env := env) e f32 (updateHit p a 82 4 .x11 528384 (by decide))
  let v34 := update p v33 90 2 .x12 0
  obtain ⟨run34,f34⟩ := step90 (env := env) e f33
  let v35 := update p v34 92 4 .x17 198
  obtain ⟨run35,f35⟩ := step92 (env := env) e f34
  have r9 := ((updateOther p v34 92 4 .x17 .x9 198 (by decide) (by decide) (by decide)).trans ((updateOther p v33 90 2 .x12 .x9 0 (by decide) (by decide) (by decide)).trans ((updateOther p v32 86 4 .x11 .x9 526338 (by decide) (by decide) (by decide)).trans ((updateOther p a 82 4 .x11 .x9 528384 (by decide) (by decide) (by decide)).trans ha.ctx))))
  have r18 := ((updateOther p v34 92 4 .x17 .x18 198 (by decide) (by decide) (by decide)).trans ((updateOther p v33 90 2 .x12 .x18 0 (by decide) (by decide) (by decide)).trans ((updateOther p v32 86 4 .x11 .x18 526338 (by decide) (by decide) (by decide)).trans ((updateOther p a 82 4 .x11 .x18 528384 (by decide) (by decide) (by decide)).trans ha.input))))
  have r19 := ((updateOther p v34 92 4 .x17 .x19 198 (by decide) (by decide) (by decide)).trans ((updateOther p v33 90 2 .x12 .x19 0 (by decide) (by decide) (by decide)).trans ((updateOther p v32 86 4 .x11 .x19 526338 (by decide) (by decide) (by decide)).trans ((updateOther p a 82 4 .x11 .x19 528384 (by decide) (by decide) (by decide)).trans ha.output))))
  have r10 := ((updateOther p v34 92 4 .x17 .x10 198 (by decide) (by decide) (by decide)).trans ((updateOther p v33 90 2 .x12 .x10 0 (by decide) (by decide) (by decide)).trans ((updateOther p v32 86 4 .x11 .x10 526338 (by decide) (by decide) (by decide)).trans ((updateOther p a 82 4 .x11 .x10 528384 (by decide) (by decide) (by decide)).trans domain))))
  have r11 := ((updateOther p v34 92 4 .x17 .x11 198 (by decide) (by decide) (by decide)).trans ((updateOther p v33 90 2 .x12 .x11 0 (by decide) (by decide) (by decide)).trans (updateHit p v32 86 4 .x11 526338 (by decide))))
  have r12 := ((updateOther p v34 92 4 .x17 .x12 198 (by decide) (by decide) (by decide)).trans (updateHit p v33 90 2 .x12 0 (by decide)))
  have r17 := (updateHit p v34 92 4 .x17 198 (by decide))
  have pos : Positioned c p s v35 96 r none :=
    ⟨f35,r9,r18,r19,(fun _ he => by cases he),ha.draft⟩
  refine ⟨v35,first.append (((run32.append run33).append run34).append run35),pos,prepare e pos rfl rfl ?_ ?_⟩
  · simp only [Defined,ShellBind.socket]
    erw [r17,r10,r11,r12];simp
  · simp only [ShellBind.socket,Arguments,args]
    erw [r17,r10,r11,r12]
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
