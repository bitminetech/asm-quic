import Proofs.QuicShellReceiveRISCV64Put
import Proofs.QuicShellReceiveHeader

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

theorem step126 (e : Loaded c l p s) (f : At c p s t 13 126)
    (off : Nat) (fit : (off+56)+8 ≤ p.extent) (al : (off+56)%8 = 0)
    (src : t.regs.get? .x21 = some (plus p.list off)) (val : Word)
    (value : t.regs.get? .x10 = some val) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 126 4 (.store (off+56) 8)]
      (emit c p t 126 (off+56) val) ∧ At c p s (emit c p t 126 (off+56) val) 13 130 := by
  refine emitTrace e f (by decide) (by decide) fit al 56 (r 10) (r 21) val (plus p.list off)
    (decoded126 e f) ?_ (read21 _ _ ((read_put_other _ .nextPC .x21 _ (by decide)).trans src))
    (read10 _ _ ((read_put_other _ .nextPC .x10 _ (by decide)).trans value)) ?_
  · exact plus_add p.list off 56
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 126 (by decide)]
    change (do let x ← t.regs.get? .x21
               pure (⟨plus p.entry 126,4,[(.write,x+56,8)]⟩ : Event)) = _
    rw [src]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step138 (e : Loaded c l p s) (f : At c p s t 13 138)
    (off : Nat) (fit : off+8 ≤ p.extent) (al : off%8 = 0)
    (src : t.regs.get? .x21 = some (plus p.list off)) (val : Word)
    (value : t.regs.get? .x5 = some val) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 138 4 (.store off 8)]
      (emit c p t 138 off val) ∧ At c p s (emit c p t 138 off val) 13 142 := by
  refine emitTrace e f (by decide) (by decide) fit al 0 (r 5) (r 21) val (plus p.list off)
    (decoded138 e f) ?_ (read21 _ _ ((read_put_other _ .nextPC .x21 _ (by decide)).trans src))
    (read5 _ _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans value)) ?_
  · exact plus_add p.list off 0
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 138 (by decide)]
    change (do let x ← t.regs.get? .x21
               pure (⟨plus p.entry 138,4,[(.write,x+0,8)]⟩ : Event)) = _
    rw [src]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step144 (e : Loaded c l p s) (f : At c p s t 13 144)
    (off : Nat) (fit : (off+8)+8 ≤ p.extent) (al : (off+8)%8 = 0)
    (src : t.regs.get? .x21 = some (plus p.list off)) (val : Word)
    (value : t.regs.get? .x6 = some val) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 144 4 (.store (off+8) 8)]
      (emit c p t 144 (off+8) val) ∧ At c p s (emit c p t 144 (off+8) val) 13 148 := by
  refine emitTrace e f (by decide) (by decide) fit al 8 (r 6) (r 21) val (plus p.list off)
    (decoded144 e f) ?_ (read21 _ _ ((read_put_other _ .nextPC .x21 _ (by decide)).trans src))
    (read6 _ _ ((read_put_other _ .nextPC .x6 _ (by decide)).trans value)) ?_
  · exact plus_add p.list off 8
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 144 (by decide)]
    change (do let x ← t.regs.get? .x21
               pure (⟨plus p.entry 144,4,[(.write,x+8,8)]⟩ : Event)) = _
    rw [src]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step148 (e : Loaded c l p s) (f : At c p s t 13 148)
    (off : Nat) (fit : (off+16)+8 ≤ p.extent) (al : (off+16)%8 = 0)
    (src : t.regs.get? .x21 = some (plus p.list off)) (val : Word)
    (value : t.regs.get? .x19 = some val) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 148 4 (.store (off+16) 8)]
      (emit c p t 148 (off+16) val) ∧ At c p s (emit c p t 148 (off+16) val) 13 152 := by
  refine emitTrace e f (by decide) (by decide) fit al 16 (r 19) (r 21) val (plus p.list off)
    (decoded148 e f) ?_ (read21 _ _ ((read_put_other _ .nextPC .x21 _ (by decide)).trans src))
    (read19 _ _ ((read_put_other _ .nextPC .x19 _ (by decide)).trans value)) ?_
  · exact plus_add p.list off 16
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 148 (by decide)]
    change (do let x ← t.regs.get? .x21
               pure (⟨plus p.entry 148,4,[(.write,x+16,8)]⟩ : Event)) = _
    rw [src]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step158 (e : Loaded c l p s) (f : At c p s t 13 158)
    (fit : 16+8 ≤ p.extent) (al : 16%8 = 0)
    (src : t.regs.get? .x18 = some p.list) (val : Word)
    (value : t.regs.get? .x6 = some val) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 158 4 (.store 16 8)]
      (emit c p t 158 16 val) ∧ At c p s (emit c p t 158 16 val) 13 162 := by
  refine emitTrace e f (by decide) (by decide) fit al 16 (r 6) (r 18) val p.list
    (decoded158 e f) ?_ (read18 _ _ ((read_put_other _ .nextPC .x18 _ (by decide)).trans src))
    (read6 _ _ ((read_put_other _ .nextPC .x6 _ (by decide)).trans value)) ?_
  · rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 158 (by decide)]
    change (do let x ← t.regs.get? .x18
               pure (⟨plus p.entry 158,4,[(.write,x+16,8)]⟩ : Event)) = _
    rw [src]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step130 (e : Loaded c l p s) (f : At c p s t 13 130)
    (x : Word) (src : t.regs.get? .x10 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 130 4 .none]
      (update p t 130 4 .x5 (x+71)) ∧
    At c p s (update p t 130 4 .x5 (x+71)) 13 134 := by
  refine regStep e f (by decide) (by decide) (decoded130 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 130 4
    have rx := read10 u x ((read_put_other _ .nextPC .x10 _ (by decide)).trans src)
    exact add_immediate 71 (r 10) (r 5) x rx (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 130 (by decide)]
    rfl

theorem step162 (e : Loaded c l p s) (f : At c p s t 13 162)
    (x : Word) (src : t.regs.get? .x21 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 162 4 .none]
      (update p t 162 4 .x11 (x+24)) ∧
    At c p s (update p t 162 4 .x11 (x+24)) 13 166 := by
  refine regStep e f (by decide) (by decide) (decoded162 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 162 4
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans src)
    exact add_immediate 24 (r 21) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 162 (by decide)]
    rfl

theorem step166 (e : Loaded c l p s) (f : At c p s t 13 166)
    (x : Word) (src : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 166 2 .none]
      (update p t 166 2 .x10 (x+112)) ∧
    At c p s (update p t 166 2 .x10 (x+112)) 13 168 := by
  refine regStep e f (by decide) (by decide) (decoded166 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 166 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans src)
    exact add_immediate 112 (r 2) (r 10) x rx (write10 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 166 (by decide)]
    rfl

theorem step134 (e : Loaded c l p s) (f : At c p s t 13 134)
    (x : Word) (src : t.regs.get? .x5 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 134 4 .none]
      (update p t 134 4 .x5 (x &&& (-8#64))) ∧
    At c p s (update p t 134 4 .x5 (x &&& (-8#64))) 13 138 := by
  refine regStep e f (by decide) (by decide) (decoded134 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 134 4
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans src)
    change (execute_ITYPE 4088 (r 5) (r 5) .ANDI).run u = _
    simp only [execute_ITYPE,run_bind,rx,run_pure]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 134 (by decide)]
    rfl

theorem step142 (e : Loaded c l p s) (f : At c p s t 13 142)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 142 2 .none]
      (update p t 142 2 .x6 1) ∧
    At c p s (update p t 142 2 .x6 1) 13 144 := by
  refine regStep e f (by decide) (by decide) (decoded142 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 142 2
    exact add_immediate 1 (r 0) (r 6) 0 rfl (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 142 (by decide)]
    rfl

theorem step156 (e : Loaded c l p s) (f : At c p s t 13 156)
    (x y : Word) (hx : t.regs.get? .x6 = some x)
    (hy : t.regs.get? .x5 = some y) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 156 2 .none]
      (update p t 156 2 .x6 (x+y)) ∧
    At c p s (update p t 156 2 .x6 (x+y)) 13 158 := by
  refine regStep e f (by decide) (by decide) (decoded156 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 156 2
    have rx := read6 u x ((read_put_other _ .nextPC .x6 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    exact executeAdd u (r 6) (r 5) (r 6) x y rx ry _ (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 156 (by decide)]
    rfl

theorem step152 (e : Loaded c l p s) (f : At c p s t 13 152)
    (fits : 16+8 ≤ p.extent)
    (src : t.regs.get? .x18 = some p.list) (value : Word)
    (val : word t (c.physical (plus p.list 16)) = value) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 152 4 (.part 16 8)]
      (update p t 152 4 .x6 value) ∧
    At c p s (update p t 152 4 .x6 value) 13 156 := by
  refine regStep e f (by decide) (by decide) (decoded152 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 152 4
    have fu := f.toSaved.nextPC 152 4
    have src' := read18 u _ ((read_put_other _ .nextPC .x18 _ (by decide)).trans src)
    change (execute_LOAD 16 (r 18) (r 6) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write6 u value)
    change (vmem_read (r 18) (16#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [← val,e.native.linear _ (by omega)]
      exact e.partRead u fu.stable 16 fits (by decide)
    · exact alignedOffset _ _ e.geometry.listAlign (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 152 (by decide)]
    change (do let x ← t.regs.get? .x18
               pure (⟨plus p.entry 152,4,[(.read,x+16,8)]⟩ : Event)) = _
    rw [src]
    rfl


end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
