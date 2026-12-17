import Proofs.QuicShellBindRISCV64Put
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
variable {rpt : Report}

theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    id*40+arg+16#64 = plus arg (16+40 * id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rw [BitVec.add_comm _ arg]
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

theorem step248 (e : Loaded c l p s) (f : At c p s t 13 248)
    (src : t.regs.get? .x9 = some p.arg) (value : Word)
    (eq : ((model c).reader t).word (p.arg+8) = some value) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 248 4 (.buffer .read 8 8)]
      (update p t 248 4 .x5 value) ∧
    At c p s (update p t 248 4 .x5 value) 13 252 := by
  refine regStep e f (by decide) (by decide) (decoded248 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 248 4
    have fu := f.toSaved.nextPC 248 4
    have src' := read9 u _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 9) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 9) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.contextRead u fu.stable 8 ⟨by decide,by decide⟩
      have val : word t (plus (c.physical p.arg) 8) = value :=
        Option.some.inj ((tableWord e t 8 (by decide)).symm.trans eq)
      rw [← val]
      exact grant
    · exact alignedOffset _ _ e.geometry.aligned (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 248 (by decide)]
    change (do let x ← t.regs.get? .x9
               pure (⟨plus p.entry 248,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step278 (e : Loaded c l p s) (f : At c p s t 13 278)
    (src : t.regs.get? .x9 = some p.arg) (value : Word)
    (eq : ((model c).reader t).word (p.arg+8) = some value) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 278 4 (.buffer .read 8 8)]
      (update p t 278 4 .x5 value) ∧
    At c p s (update p t 278 4 .x5 value) 13 282 := by
  refine regStep e f (by decide) (by decide) (decoded278 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 278 4
    have fu := f.toSaved.nextPC 278 4
    have src' := read9 u _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 9) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 9) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.contextRead u fu.stable 8 ⟨by decide,by decide⟩
      have val : word t (plus (c.physical p.arg) 8) = value :=
        Option.some.inj ((tableWord e t 8 (by decide)).symm.trans eq)
      rw [← val]
      exact grant
    · exact alignedOffset _ _ e.geometry.aligned (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 278 (by decide)]
    change (do let x ← t.regs.get? .x9
               pure (⟨plus p.entry 278,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step256 (e : Loaded c l p s) (f : At c p s t 13 256)
    (x y : Word) (hx : t.regs.get? .x5 = some x)
    (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 256 4 .none]
      (update p t 256 4 .x21 (x*y)) ∧
    At c p s (update p t 256 4 .x21 (x*y)) 13 260 := by
  refine regStep e f (by decide) (by decide) (decoded256 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 256 4
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeMul u (r 5) (r 6) (r 21) x y rx ry _ (write21 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 256 (by decide)]
    rfl

theorem step260 (e : Loaded c l p s) (f : At c p s t 13 260)
    (x y : Word) (hx : t.regs.get? .x21 = some x)
    (hy : t.regs.get? .x9 = some y) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 260 2 .none]
      (update p t 260 2 .x21 (x+y)) ∧
    At c p s (update p t 260 2 .x21 (x+y)) 13 262 := by
  refine regStep e f (by decide) (by decide) (decoded260 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 260 2
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans hx)
    have ry := read9 u y ((read_put_other _ .nextPC .x9 _ (by decide)).trans hy)
    exact executeAdd u (r 21) (r 9) (r 21) x y rx ry _ (write21 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 260 (by decide)]
    rfl

theorem step264 (e : Loaded c l p s) (h : At c p s t 13 264)
    (fit : AlignedWord n) (base : t.regs.get? .x21 = some (plus p.arg n))
    (val : Word) (src : t.regs.get? .x20 = some val) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 264 4 (.buffer .write n 8)]
      (putTable c p t 264 n val) ∧
    At c p s (putTable c p t 264 n val) 13 268 := by
  let u := stage p t 264 4
  have p1 := read21 u _ ((read_put_other _ .nextPC .x21 _ (by decide)).trans base)
  have p2 := read20 u _ ((read_put_other _ .nextPC .x20 _ (by decide)).trans src)
  refine putTableTrace (n := n) e h (by decide) (by decide) fit
    0 (r 20) (r 21) val (plus p.arg n) (decoded264 e h) ?_ p1 p2 ?_
  · simp [plus,sign_extend];rfl
  · simp only [observe,h.pc,Bind.bind,Option.bind,offsetAt _ 264 (by decide)]
    change (do let x ← t.regs.get? .x21
               pure (⟨plus p.entry 264,4,[(.write,x+0,8)]⟩ : Event)) = _
    rw [base]
    simp [plus]

theorem step282 (e : Loaded c l p s) (h : At c p s t 13 282)
    (base : t.regs.get? .x19 = some p.list)
    (val : Word) (src : t.regs.get? .x5 = some val) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 282 4 (.store 0 8)]
      (emit c p t 282 0 val) ∧
    At c p s (emit c p t 282 0 val) 13 286 := by
  let u := stage p t 282 4
  have p1 := read19 u _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans base)
  have p2 := read5 u _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans src)
  refine emitTrace (n := 0) e h (by decide) (by decide) (by decide)
    0 (r 5) (r 19) val p.list (decoded282 e h) ?_ p1 p2 ?_
  · simp [plus,sign_extend];rfl
  · simp only [observe,h.pc,Bind.bind,Option.bind,offsetAt _ 282 (by decide)]
    change (do let x ← t.regs.get? .x19
               pure (⟨plus p.entry 282,4,[(.write,x+0,8)]⟩ : Event)) = _
    rw [base]
    simp [plus]

theorem step288 (e : Loaded c l p s) (h : At c p s t 13 288)
    (base : t.regs.get? .x9 = some p.arg)
    (val : Word) (src : t.regs.get? .x5 = some val) :
    Segment (engine c p env) p.ret t [cpu .bind .linuxRV p 288 4 (.buffer .write 8 8)]
      (putTable c p t 288 8 val) ∧
    At c p s (putTable c p t 288 8 val) 13 292 := by
  let u := stage p t 288 4
  have p1 := read9 u _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans base)
  have p2 := read5 u _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans src)
  refine putTableTrace (n := 8) e h (by decide) (by decide) ⟨by decide,by decide⟩
    8 (r 5) (r 9) val p.arg (decoded288 e h) ?_ p1 p2 ?_
  · rfl
  · simp only [observe,h.pc,Bind.bind,Option.bind,offsetAt _ 288 (by decide)]
    change (do let x ← t.regs.get? .x9
               pure (⟨plus p.entry 288,4,[(.write,x+8,8)]⟩ : Event)) = _
    rw [base]
    simp [plus]


structure CopyStart (c : Layout) (p : Key) (s t : RAMMachine) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends At c p s t 13 loc where
  ctx : t.regs.get? .x9 = some p.arg
  output : t.regs.get? .x19 = some p.list
  data : Named c p w env t
  row : Bind.Recorded p ((model c).reader s) ((model c).reader t) w env fd

end Quic.ShellUDP.Bind.RISCV64.BindProof
