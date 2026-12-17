import Proofs.QuicShellReceiveRISCV64Length
import Proofs.QuicShellReceiveRegions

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

theorem step84 (e : Loaded c l p s) (f : At c p s t 13 84)
    (x y : Word) (hx : t.regs.get? .x21 = some x)
    (hy : t.regs.get? .x18 = some y) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 84 2 .none]
      (update p t 84 2 .x21 (x+y)) ∧
    At c p s (update p t 84 2 .x21 (x+y)) 13 86 := by
  refine regStep e f (by decide) (by decide) (decoded84 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 84 2
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans hx)
    have ry := read18 u y ((read_put_other _ .nextPC .x18 _ (by decide)).trans hy)
    exact executeAdd u (r 21) (r 18) (r 21) x y rx ry _ (write21 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 84 (by decide)]
    rfl

theorem step86 (e : Loaded c l p s) (f : At c p s t 13 86)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 86 4 .none]
      (update p t 86 4 .x5 32) ∧
    At c p s (update p t 86 4 .x5 32) 13 90 := by
  refine regStep e f (by decide) (by decide) (decoded86 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 86 4
    exact add_immediate 32 (r 0) (r 5) 0 rfl (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 86 (by decide)]
    rfl

theorem step98 (e : Loaded c l p s) (f : At c p s t 13 98)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 98 2 .none]
      (update p t 98 2 .x12 1) ∧
    At c p s (update p t 98 2 .x12 1) 13 100 := by
  refine regStep e f (by decide) (by decide) (decoded98 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 98 2
    exact add_immediate 1 (r 0) (r 12) 0 rfl (write12 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 98 (by decide)]
    rfl

theorem step102 (e : Loaded c l p s) (f : At c p s t 13 102)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 102 4 .none]
      (update p t 102 4 .x13 64) ∧
    At c p s (update p t 102 4 .x13 64) 13 106 := by
  refine regStep e f (by decide) (by decide) (decoded102 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 102 4
    exact add_immediate 64 (r 0) (r 13) 0 rfl (write13 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 102 (by decide)]
    rfl

theorem step110 (e : Loaded c l p s) (f : At c p s t 13 110)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 110 4 .none]
      (update p t 110 4 .x17 207) ∧
    At c p s (update p t 110 4 .x17 207) 13 114 := by
  refine regStep e f (by decide) (by decide) (decoded110 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 110 4
    exact add_immediate 207 (r 0) (r 17) 0 rfl (write17 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 110 (by decide)]
    rfl

theorem step92 (e : Loaded c l p s) (f : At c p s t 13 92)
    (x : Word) (src : t.regs.get? .x20 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 92 2 .none]
      (update p t 92 2 .x10 x) ∧
    At c p s (update p t 92 2 .x10 x) 13 94 := by
  refine regStep e f (by decide) (by decide) (decoded92 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 92 2
    have rx := read20 u x ((read_put_other _ .nextPC .x20 _ (by decide)).trans src)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    apply executeAdd u (r 0) (r 20) (r 10) 0 x zero rx
    erw [BitVec.zero_add];exact write10 u _
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 92 (by decide)]
    rfl

theorem step94 (e : Loaded c l p s) (f : At c p s t 13 94)
    (x : Word) (src : t.regs.get? .x21 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 94 4 .none]
      (update p t 94 4 .x11 (x+64)) ∧
    At c p s (update p t 94 4 .x11 (x+64)) 13 98 := by
  refine regStep e f (by decide) (by decide) (decoded94 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 94 4
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans src)
    exact add_immediate 64 (r 21) (r 11) x rx (write11 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 94 (by decide)]
    rfl

theorem step106 (e : Loaded c l p s) (f : At c p s t 13 106)
    (x : Word) (src : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 106 2 .none]
      (update p t 106 2 .x14 (x+112)) ∧
    At c p s (update p t 106 2 .x14 (x+112)) 13 108 := by
  refine regStep e f (by decide) (by decide) (decoded106 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 106 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans src)
    exact add_immediate 112 (r 2) (r 14) x rx (write14 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 106 (by decide)]
    rfl

theorem step108 (e : Loaded c l p s) (f : At c p s t 13 108)
    (x : Word) (src : t.regs.get? .x2 = some x) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 108 2 .none]
      (update p t 108 2 .x15 (x+144)) ∧
    At c p s (update p t 108 2 .x15 (x+144)) 13 110 := by
  refine regStep e f (by decide) (by decide) (decoded108 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 108 2
    have rx := read2 u x ((read_put_other _ .nextPC .x2 _ (by decide)).trans src)
    exact add_immediate 144 (r 2) (r 15) x rx (write15 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 108 (by decide)]
    rfl

theorem step100 (e : Loaded c l p s) (f : At c p s t 13 100)
    (src : t.regs.get? .x12 = some 1) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 100 2 .none]
      (update p t 100 2 .x12 2048) ∧
    At c p s (update p t 100 2 .x12 2048) 13 102 := by
  refine regStep e f (by decide) (by decide) (decoded100 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 100 2
    have rx := read12 u 1 ((read_put_other _ .nextPC .x12 _ (by decide)).trans src)
    change (execute_SHIFTIOP 11 (r 12) (r 12) .SLLI).run u = _
    simp only [execute_SHIFTIOP,run_bind,rx,run_pure,write12]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 100 (by decide)]
    rfl

structure Initialized (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off 92 t where
  handle : t.regs.get? .x20 = some fd
  ptr : t.regs.get? .x21 = some (plus p.list off)
  room : off+2112 ≤ p.extent
  len : ((word t (c.physical (lenPtr .linuxRV p))).setWidth 32).zeroExtend 64 = 32

theorem initializeLength (e : Loaded c l p s) (h : Space c p s w past i off fd u) :
    ∃ t, Segment (engine c p env) p.ret u ((preparePlan p .linuxRV).take 3) t ∧
      Initialized c p s w past i off fd t := by
  let pos := BitVec.ofNat 64 off
  let a := update p u 84 2 .x21 (pos+p.list)
  let b := update p a 86 4 .x5 32
  let v := put (storeLen c (stage p b 90 2)) .PC (plus p.entry 92)
  obtain ⟨r1,f1⟩ := step84 (env := env) e h.toAt pos p.list h.cursor h.list
  obtain ⟨r2,f2⟩ := step86 (env := env) e f1
  obtain ⟨r3,f3⟩ := step90 (env := env) e f2 (updateHit p a 86 4 .x5 32 (by decide))
  have high := h.log.high
  have low := h.log.minimum
  have bytes (j : Nat) (hj : j < p.extent) :
      read v (c.physical (plus p.list j)) = read u (c.physical (plus p.list j)) := by
    have away := e.native.apart _ (eventByte e hj)
    unfold Quic.ShellSockaddr.RISCV64.read
    change ((storeLen c (stage p b 90 2)).mem[(c.physical (plus p.list j)).toNat]?).getD 0 = _
    rw [lenOutside _ _ _ ?_]
    · rfl
    intro k hk eq
    apply away
    rw [BitVec.eq_of_toNat_eq eq]
    exact lenByte e hk
  have kept : Kept p off ((model c).reader u) ((model c).reader v) :=
    ⟨fun j _ hj _ => congrArg some (wordPreserved e (i := j) (by omega)
       (fun k _ _ => bytes k (by omega))),fun j _ hj => bytes j (by omega)⟩
  have log := h.log.keep kept (congrArg some (wordPreserved e (i := 16) (by omega)
    (fun k _ _ => bytes k (by omega))))
  have other (q : Register) (pc : q ≠ .PC) (np : q ≠ .nextPC) (dst : q ≠ .x5) :
      v.regs.get? q = a.regs.get? q :=
    (read_put_other (storeLen c (stage p b 90 2)) .PC q _ pc).trans
      ((read_put_other b .nextPC q _ np).trans (updateOther p a 86 4 .x5 q 32 pc dst np))
  have before (q : Register) (pc : q ≠ .PC) (np : q ≠ .nextPC) (dst : q ≠ .x5) (ptr : q ≠ .x21) :=
    (other q pc np dst).trans (updateOther p u 84 2 .x21 q (pos+p.list) pc ptr np)
  refine ⟨v,(r1.append r2).append r3,⟨⟨f3,
    (before _ (by decide) (by decide) (by decide) (by decide)).trans h.ctx,
    (before _ (by decide) (by decide) (by decide) (by decide)).trans h.list,
    (before _ (by decide) (by decide) (by decide) (by decide)).trans h.index,log⟩,
    (before _ (by decide) (by decide) (by decide) (by decide)).trans h.handle,
    ?_,h.room,?_⟩⟩
  · refine (other _ (by decide) (by decide) (by decide)).trans
      ((updateHit p u 84 2 .x21 (pos+p.list) (by decide)).trans ?_)
    rw [BitVec.add_comm];rfl
  · unfold lenPtr
    rw [e.native.stackMap _ (by decide)]
    exact lenValue c (stage p b 90 2)

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
