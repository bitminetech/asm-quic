import Proofs.QuicShellSendRISCV64Steps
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

theorem step30 (e : Loaded c l p s) (f : At c p s t 13 30)
    (off : Nat) (fits : off+8+8 ≤ p.extent) (al : off%8 = 0)
    (src : t.regs.get? .x11 = some (plus p.list off)) (value : Word)
    (word : mappedBytes c.mapping (plus p.list off+8) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 30 4 (.part (off+8) 8)]
      (update p t 30 4 .x5 value) ∧
    At c p s (update p t 30 4 .x5 value) 13 34 := by
  refine regStep e f (by decide) (by decide) (decoded30 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 30 4
    have fu := f.toSaved.nextPC 30 4
    have src' := read11 u _ ((read_put_other _ .nextPC .x11 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 11) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 11) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.partRead u fu.stable (off+8) fits (by omega)
      rw [← word]
      exact (show plus p.list (off+8) = plus p.list off+8 from (Send.plus_add _ _ 8).symm) ▸ grant
    · have base := e.geometry.listAlign
      have eq := Send.cursorNat e.geometry (off := off) (by omega)
      exact alignedOffset _ _ (by omega) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 30 (by decide)]
    change (do let x ← t.regs.get? .x11
               pure (⟨plus p.entry 30,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step38 (e : Loaded c l p s) (f : At c p s t 13 38)
    (off : Nat) (fits : off+16+8 ≤ p.extent) (al : off%8 = 0)
    (src : t.regs.get? .x11 = some (plus p.list off)) (value : Word)
    (word : mappedBytes c.mapping (plus p.list off+16) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 38 4 (.part (off+16) 8)]
      (update p t 38 4 .x6 value) ∧
    At c p s (update p t 38 4 .x6 value) 13 42 := by
  refine regStep e f (by decide) (by decide) (decoded38 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 38 4
    have fu := f.toSaved.nextPC 38 4
    have src' := read11 u _ ((read_put_other _ .nextPC .x11 _ (by decide)).trans src)
    change (execute_LOAD 16 (r 11) (r 6) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write6 u value)
    change (vmem_read (r 11) (16#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.partRead u fu.stable (off+16) fits (by omega)
      rw [← word]
      exact (show plus p.list (off+16) = plus p.list off+16 from (Send.plus_add _ _ 16).symm) ▸ grant
    · have base := e.geometry.listAlign
      have eq := Send.cursorNat e.geometry (off := off) (by omega)
      exact alignedOffset _ _ (by omega) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 38 (by decide)]
    change (do let x ← t.regs.get? .x11
               pure (⟨plus p.entry 38,4,[(.read,x+16,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step52 (e : Loaded c l p s) (f : At c p s t 13 52)
    (off : Nat) (fits : off+0+8 ≤ p.extent) (al : off%8 = 0)
    (src : t.regs.get? .x20 = some (plus p.list off)) (value : Word)
    (word : mappedBytes c.mapping (plus p.list off+0) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 52 4 (.part (off+0) 8)]
      (update p t 52 4 .x5 value) ∧
    At c p s (update p t 52 4 .x5 value) 13 56 := by
  refine regStep e f (by decide) (by decide) (decoded52 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 52 4
    have fu := f.toSaved.nextPC 52 4
    have src' := read20 u _ ((read_put_other _ .nextPC .x20 _ (by decide)).trans src)
    change (execute_LOAD 0 (r 20) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 20) (0#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.partRead u fu.stable (off+0) fits (by omega)
      rw [← word]
      exact (show plus p.list (off+0) = plus p.list off+0 from (Send.plus_add _ _ 0).symm) ▸ grant
    · have base := e.geometry.listAlign
      have eq := Send.cursorNat e.geometry (off := off) (by omega)
      exact alignedOffset _ _ (by omega) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 52 (by decide)]
    change (do let x ← t.regs.get? .x20
               pure (⟨plus p.entry 52,4,[(.read,x+0,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step58 (e : Loaded c l p s) (f : At c p s t 13 58)
    (off : Nat) (fits : off+8+8 ≤ p.extent) (al : off%8 = 0)
    (src : t.regs.get? .x20 = some (plus p.list off)) (value : Word)
    (word : mappedBytes c.mapping (plus p.list off+8) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 58 4 (.part (off+8) 8)]
      (update p t 58 4 .x5 value) ∧
    At c p s (update p t 58 4 .x5 value) 13 62 := by
  refine regStep e f (by decide) (by decide) (decoded58 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 58 4
    have fu := f.toSaved.nextPC 58 4
    have src' := read20 u _ ((read_put_other _ .nextPC .x20 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 20) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 20) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.partRead u fu.stable (off+8) fits (by omega)
      rw [← word]
      exact (show plus p.list (off+8) = plus p.list off+8 from (Send.plus_add _ _ 8).symm) ▸ grant
    · have base := e.geometry.listAlign
      have eq := Send.cursorNat e.geometry (off := off) (by omega)
      exact alignedOffset _ _ (by omega) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 58 (by decide)]
    change (do let x ← t.regs.get? .x20
               pure (⟨plus p.entry 58,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step68 (e : Loaded c l p s) (f : At c p s t 13 68)
    (off : Nat) (fits : off+16+8 ≤ p.extent) (al : off%8 = 0)
    (src : t.regs.get? .x20 = some (plus p.list off)) (value : Word)
    (word : mappedBytes c.mapping (plus p.list off+16) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 68 4 (.part (off+16) 8)]
      (update p t 68 4 .x5 value) ∧
    At c p s (update p t 68 4 .x5 value) 13 72 := by
  refine regStep e f (by decide) (by decide) (decoded68 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 68 4
    have fu := f.toSaved.nextPC 68 4
    have src' := read20 u _ ((read_put_other _ .nextPC .x20 _ (by decide)).trans src)
    change (execute_LOAD 16 (r 20) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 20) (16#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.partRead u fu.stable (off+16) fits (by omega)
      rw [← word]
      exact (show plus p.list (off+16) = plus p.list off+16 from (Send.plus_add _ _ 16).symm) ▸ grant
    · have base := e.geometry.listAlign
      have eq := Send.cursorNat e.geometry (off := off) (by omega)
      exact alignedOffset _ _ (by omega) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 68 (by decide)]
    change (do let x ← t.regs.get? .x20
               pure (⟨plus p.entry 68,4,[(.read,x+16,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step114 (e : Loaded c l p s) (f : At c p s t 13 114)
    (off : Nat) (fits : off+56+8 ≤ p.extent) (al : off%8 = 0)
    (src : t.regs.get? .x20 = some (plus p.list off)) (value : Word)
    (word : mappedBytes c.mapping (plus p.list off+56) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 114 4 (.part (off+56) 8)]
      (update p t 114 4 .x12 value) ∧
    At c p s (update p t 114 4 .x12 value) 13 118 := by
  refine regStep e f (by decide) (by decide) (decoded114 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 114 4
    have fu := f.toSaved.nextPC 114 4
    have src' := read20 u _ ((read_put_other _ .nextPC .x20 _ (by decide)).trans src)
    change (execute_LOAD 56 (r 20) (r 12) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write12 u value)
    change (vmem_read (r 20) (56#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · have grant := e.partRead u fu.stable (off+56) fits (by omega)
      rw [← word]
      exact (show plus p.list (off+56) = plus p.list off+56 from (Send.plus_add _ _ 56).symm) ▸ grant
    · have base := e.geometry.listAlign
      have eq := Send.cursorNat e.geometry (off := off) (by omega)
      exact alignedOffset _ _ (by omega) (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 114 (by decide)]
    change (do let x ← t.regs.get? .x20
               pure (⟨plus p.entry 114,4,[(.read,x+56,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem step34 (e : Loaded c l p s) (f : At c p s t 13 34)
    (x y : Word) (hx : t.regs.get? .x11 = some x)
    (hy : t.regs.get? .x5 = some y) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 34 4 .none]
      (update p t 34 4 .x18 (x+y)) ∧
    At c p s (update p t 34 4 .x18 (x+y)) 13 38 := by
  refine regStep e f (by decide) (by decide) (decoded34 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 34 4
    have rx := read11 u x ((read_put_other _ .nextPC .x11 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    exact executeAdd u (r 11) (r 5) (r 18) x y rx ry _ (write18 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 34 (by decide)]
    rfl

theorem step42 (e : Loaded c l p s) (f : At c p s t 13 42)
    (x y : Word) (hx : t.regs.get? .x18 = some x)
    (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 42 4 .none]
      (update p t 42 4 .x19 (x+y)) ∧
    At c p s (update p t 42 4 .x19 (x+y)) 13 46 := by
  refine regStep e f (by decide) (by decide) (decoded42 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 42 4
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeAdd u (r 18) (r 6) (r 19) x y rx ry _ (write19 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 42 (by decide)]
    rfl

theorem step56 (e : Loaded c l p s) (f : At c p s t 13 56)
    (x y : Word) (hx : t.regs.get? .x18 = some x)
    (hy : t.regs.get? .x5 = some y) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 56 2 .none]
      (update p t 56 2 .x18 (x+y)) ∧
    At c p s (update p t 56 2 .x18 (x+y)) 13 58 := by
  refine regStep e f (by decide) (by decide) (decoded56 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 56 2
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have ry := read5 u y ((read_put_other _ .nextPC .x5 _ (by decide)).trans hy)
    exact executeAdd u (r 18) (r 5) (r 18) x y rx ry _ (write18 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 56 (by decide)]
    rfl

theorem step84 (e : Loaded c l p s) (f : At c p s t 13 84)
    (x y : Word) (hx : t.regs.get? .x5 = some x)
    (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 84 4 .none]
      (update p t 84 4 .x21 (x*y)) ∧
    At c p s (update p t 84 4 .x21 (x*y)) 13 88 := by
  refine regStep e f (by decide) (by decide) (decoded84 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 84 4
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeMul u (r 5) (r 6) (r 21) x y rx ry _ (write21 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 84 (by decide)]
    rfl

theorem step88 (e : Loaded c l p s) (f : At c p s t 13 88)
    (x y : Word) (hx : t.regs.get? .x21 = some x)
    (hy : t.regs.get? .x9 = some y) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 88 2 .none]
      (update p t 88 2 .x21 (x+y)) ∧
    At c p s (update p t 88 2 .x21 (x+y)) 13 90 := by
  refine regStep e f (by decide) (by decide) (decoded88 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 88 2
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans hx)
    have ry := read9 u y ((read_put_other _ .nextPC .x9 _ (by decide)).trans hy)
    exact executeAdd u (r 21) (r 9) (r 21) x y rx ry _ (write21 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 88 (by decide)]
    rfl

structure LoopState (c : Layout) (p : Key) (s : RAMMachine) (w : Input)
    (off loc : Nat) (t : RAMMachine) : Prop extends At c p s t 13 loc where
  ctx : t.regs.get? .x9 = some p.arg
  here : t.regs.get? .x18 = some (plus p.list off)
  limit : t.regs.get? .x19 = some (plus p.list (Send.stop w))
  aligned : off % 8 = 0

abbrev Cursor (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (off : Nat) :=
  LoopState c p s w off 46

structure Picked (c : Layout) (p : Key) (s : RAMMachine) (w : Input)
    (off next loc : Nat) (t : RAMMachine) : Prop extends LoopState c p s w next loc t where
  row : t.regs.get? .x20 = some (plus p.list off)
  startAligned : off % 8 = 0

structure Found (c : Layout) (p : Key) (s : RAMMachine) (w : Input)
    (off next : Nat) (id _fd : Word) (t : RAMMachine) : Prop extends Picked c p s w off next 80 t where
  index : t.regs.get? .x5 = some id

theorem start_linux (e : Loaded c l p s)
    (input : Send.Inputs (platform .linuxRV) ((model c).reader s) p w) :
    ∃ t, Segment (engine c p) p.ret s (Send.beginPlan p .linuxRV) t ∧ Cursor c p s w w.offset t := by
  obtain ⟨v,pre,f⟩ := prologue e
  have room := input.minimum
  let v14 := update p v 28 2 .x9 p.arg
  obtain ⟨run14,f14⟩ := step28 e f.toAt p.arg ((f.regs _ (by decide)).trans e.arg)
  let v15 := update p v14 30 4 .x5 (BitVec.ofNat 64 w.offset)
  obtain ⟨run15,f15⟩ := step30 e f14 0 (by omega) rfl (by simpa [plus] using ((updateOther p v 28 2 .x9 .x11 p.arg (by decide) (by decide) (by decide)).trans ((f.regs _ (by decide)).trans e.list))) (BitVec.ofNat 64 w.offset) (by simpa [plus] using (show mappedBytes c.mapping (p.list+8) 8 = _ from Option.some.inj input.offset))
  let v16 := update p v15 34 4 .x18 (plus p.list w.offset)
  obtain ⟨run16,f16⟩ := step34 e f15 p.list (BitVec.ofNat 64 w.offset) ((updateOther p v14 30 4 .x5 .x11 (BitVec.ofNat 64 w.offset) (by decide) (by decide) (by decide)).trans ((updateOther p v 28 2 .x9 .x11 p.arg (by decide) (by decide) (by decide)).trans ((f.regs _ (by decide)).trans e.list))) (updateHit p v14 30 4 .x5 (BitVec.ofNat 64 w.offset) (by decide))
  let v17 := update p v16 38 4 .x6 (BitVec.ofNat 64 (occupied w.rows))
  obtain ⟨run17,f17⟩ := step38 e f16 0 (by omega) rfl (by simpa [plus] using ((updateOther p v15 34 4 .x18 .x11 (plus p.list w.offset) (by decide) (by decide) (by decide)).trans ((updateOther p v14 30 4 .x5 .x11 (BitVec.ofNat 64 w.offset) (by decide) (by decide) (by decide)).trans ((updateOther p v 28 2 .x9 .x11 p.arg (by decide) (by decide) (by decide)).trans ((f.regs _ (by decide)).trans e.list))))) (BitVec.ofNat 64 (occupied w.rows)) (by simpa [plus] using (show mappedBytes c.mapping (p.list+16) 8 = _ from Option.some.inj input.used))
  let v18 := update p v17 42 4 .x19 (plus p.list w.offset+(BitVec.ofNat 64 (occupied w.rows)))
  obtain ⟨run18,f18⟩ := step42 e f17 (plus p.list w.offset) (BitVec.ofNat 64 (occupied w.rows)) ((updateOther p v16 38 4 .x6 .x18 (BitVec.ofNat 64 (occupied w.rows)) (by decide) (by decide) (by decide)).trans (updateHit p v15 34 4 .x18 (plus p.list w.offset) (by decide))) (updateHit p v16 38 4 .x6 (BitVec.ofNat 64 (occupied w.rows)) (by decide))
  refine ⟨v18,(((((pre.append run14).append run15).append run16).append run17).append run18),⟨f18,?_,?_,?_,input.valid.2.2.2.2.1⟩⟩
  · exact ((updateOther p v17 42 4 .x19 .x9 (plus p.list w.offset+(BitVec.ofNat 64 (occupied w.rows))) (by decide) (by decide) (by decide)).trans ((updateOther p v16 38 4 .x6 .x9 (BitVec.ofNat 64 (occupied w.rows)) (by decide) (by decide) (by decide)).trans ((updateOther p v15 34 4 .x18 .x9 (plus p.list w.offset) (by decide) (by decide) (by decide)).trans ((updateOther p v14 30 4 .x5 .x9 (BitVec.ofNat 64 w.offset) (by decide) (by decide) (by decide)).trans (updateHit p v 28 2 .x9 p.arg (by decide))))))
  · exact ((updateOther p v17 42 4 .x19 .x18 (plus p.list w.offset+(BitVec.ofNat 64 (occupied w.rows))) (by decide) (by decide) (by decide)).trans ((updateOther p v16 38 4 .x6 .x18 (BitVec.ofNat 64 (occupied w.rows)) (by decide) (by decide) (by decide)).trans (updateHit p v15 34 4 .x18 (plus p.list w.offset) (by decide))))
  · rw [Send.stop,← Send.plus_add]
    exact (updateHit p v17 42 4 .x19 (plus p.list w.offset+(BitVec.ofNat 64 (occupied w.rows))) (by decide))

end Quic.ShellUDP.RISCV64.SendProof
