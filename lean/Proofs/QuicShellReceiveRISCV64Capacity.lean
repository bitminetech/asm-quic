import Proofs.QuicShellReceiveRISCV64Select
import Proofs.QuicShellReceiveCapacity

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

theorem executeSub (s : RAMMachine) (lhs rhs dst : regidx) (a b : Word)
    (left : (rX_bits lhs).run s = .ok a s)
    (right : (rX_bits rhs).run s = .ok b s)
    (t : RAMMachine) (written : (wX_bits dst (a - b)).run s = .ok () t) :
    (execute_RTYPE rhs lhs dst .SUB).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_RTYPE, run_bind, run_pure, left, right]
  erw [written]
  rfl


structure Space (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off 84 t where
  handle : t.regs.get? .x20 = some fd
  room : off+2112 ≤ p.extent
  cursor : t.regs.get? .x21 = some (BitVec.ofNat 64 off)

theorem step56 (e : Loaded c l p s) (f : At c p s t 13 56)
    (fits : 0+8 ≤ p.extent)
    (src : t.regs.get? .x18 = some p.list) (value : Word)
    (val : word t (c.physical (plus p.list 0)) = value) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 56 4 (.part 0 8)]
      (update p t 56 4 .x5 value) ∧
    At c p s (update p t 56 4 .x5 value) 13 60 := by
  refine regStep e f (by decide) (by decide) (decoded56 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 56 4
    have fu := f.toSaved.nextPC 56 4
    have src' := read18 u _ ((read_put_other _ .nextPC .x18 _ (by decide)).trans src)
    change (execute_LOAD 0 (r 18) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 18) (0#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [← val,e.native.linear _ (by omega)]
      exact e.partRead u fu.stable 0 fits (by decide)
    · exact alignedOffset _ _ e.geometry.listAlign (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 56 (by decide)]
    change (do let x ← t.regs.get? .x18
               pure (⟨plus p.entry 56,4,[(.read,x+0,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step60 (e : Loaded c l p s) (f : At c p s t 13 60)
    (fits : 16+8 ≤ p.extent)
    (src : t.regs.get? .x18 = some p.list) (value : Word)
    (val : word t (c.physical (plus p.list 16)) = value) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 60 4 (.part 16 8)]
      (update p t 60 4 .x6 value) ∧
    At c p s (update p t 60 4 .x6 value) 13 64 := by
  refine regStep e f (by decide) (by decide) (decoded60 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 60 4
    have fu := f.toSaved.nextPC 60 4
    have src' := read18 u _ ((read_put_other _ .nextPC .x18 _ (by decide)).trans src)
    change (execute_LOAD 16 (r 18) (r 6) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write6 u value)
    change (vmem_read (r 18) (16#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [← val,e.native.linear _ (by omega)]
      exact e.partRead u fu.stable 16 fits (by decide)
    · exact alignedOffset _ _ e.geometry.listAlign (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 60 (by decide)]
    change (do let x ← t.regs.get? .x18
               pure (⟨plus p.entry 60,4,[(.read,x+16,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step64 (e : Loaded c l p s) (f : At c p s t 13 64)
    (fits : 8+8 ≤ p.extent)
    (src : t.regs.get? .x18 = some p.list) (value : Word)
    (val : word t (c.physical (plus p.list 8)) = value) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 64 4 (.part 8 8)]
      (update p t 64 4 .x21 value) ∧
    At c p s (update p t 64 4 .x21 value) 13 68 := by
  refine regStep e f (by decide) (by decide) (decoded64 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 64 4
    have fu := f.toSaved.nextPC 64 4
    have src' := read18 u _ ((read_put_other _ .nextPC .x18 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 18) (r 21) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write21 u value)
    change (vmem_read (r 18) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [← val,e.native.linear _ (by omega)]
      exact e.partRead u fu.stable 8 fits (by decide)
    · exact alignedOffset _ _ e.geometry.listAlign (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 64 (by decide)]
    change (do let x ← t.regs.get? .x18
               pure (⟨plus p.entry 64,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step68 (e : Loaded c l p s) (f : At c p s t 13 68)
    (x y : Word) (hx : t.regs.get? .x21 = some x)
    (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 68 2 .none]
      (update p t 68 2 .x21 (x+y)) ∧
    At c p s (update p t 68 2 .x21 (x+y)) 13 70 := by
  refine regStep e f (by decide) (by decide) (decoded68 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 68 2
    have rx := read21 u x ((read_put_other _ .nextPC .x21 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeAdd u (r 21) (r 6) (r 21) x y rx ry _ (write21 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 68 (by decide)]
    rfl

theorem step70 (e : Loaded c l p s) (f : At c p s t 13 70)
    (x y : Word) (hx : t.regs.get? .x5 = some x)
    (hy : t.regs.get? .x21 = some y) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 70 4 .none]
      (update p t 70 4 .x5 (x-y)) ∧
    At c p s (update p t 70 4 .x5 (x-y)) 13 74 := by
  refine regStep e f (by decide) (by decide) (decoded70 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 70 4
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read21 u y ((read_put_other _ .nextPC .x21 _ (by decide)).trans hy)
    exact executeSub u (r 5) (r 21) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 70 (by decide)]
    rfl

theorem step74 (e : Loaded c l p s) (f : At c p s t 13 74)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 74 2 .none]
      (update p t 74 2 .x7 4096) ∧
    At c p s (update p t 74 2 .x7 4096) 13 76 := by
  refine regStep e f (by decide) (by decide) (decoded74 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 74 2
    change (execute_UTYPE 1 (r 7) .LUI).run u = _
    simp only [execute_UTYPE,run_bind,run_pure,write7]
    rfl
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 74 (by decide)]
    rfl

theorem step76 (e : Loaded c l p s) (f : At c p s t 13 76)
    (src : t.regs.get? .x7 = some 4096) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 76 4 .none]
      (update p t 76 4 .x7 2112) ∧
    At c p s (update p t 76 4 .x7 2112) 13 80 := by
  refine regStep e f (by decide) (by decide) (decoded76 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 76 4
    have rx := read7 u 4096 ((read_put_other _ .nextPC .x7 _ (by decide)).trans src)
    exact add_immediate (-1984) (r 7) (r 7) 4096 rx (write7 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 76 (by decide)]
    rfl

structure Compared (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off 80 t where
  handle : t.regs.get? .x20 = some fd
  cursor : t.regs.get? .x21 = some (BitVec.ofNat 64 off)
  avail : t.regs.get? .x5 = some (BitVec.ofNat 64 p.extent - BitVec.ofNat 64 off)
  required : t.regs.get? .x7 = some 2112

theorem capacity_linux (e : Loaded c l p s) (h : Selected c p s w past i off fd u) :
    ∃ t, Segment (engine c p env) p.ret u ((roomPlan p .linuxRV).take 7) t ∧
      Compared c p s w past i off fd t := by
  have low := h.log.minimum
  have high := h.log.high
  let cap := BitVec.ofNat 64 p.extent
  let used := BitVec.ofNat 64 (off-w.offset)
  let skip := BitVec.ofNat 64 w.offset
  have first : word u (c.physical (plus p.list 0)) = cap := by
    simpa [plus] using (show word u (c.physical p.list) = cap from Option.some.inj h.log.header)
  have second : word u (c.physical (plus p.list 16)) = used := Option.some.inj h.log.used
  have third : word u (c.physical (plus p.list 8)) = skip := Option.some.inj h.log.offset
  let v23 := update p u 56 4 .x5 cap
  obtain ⟨run23,f23⟩ := step56 (env := env) e h.toAt (by omega) h.list cap first
  let v24 := update p v23 60 4 .x6 used
  obtain ⟨run24,f24⟩ := step60 (env := env) e f23 (by omega) ((updateOther p u 56 4 .x5 .x18 cap (by decide) (by decide) (by decide)).trans h.list) used second
  let v25 := update p v24 64 4 .x21 skip
  obtain ⟨run25,f25⟩ := step64 (env := env) e f24 (by omega) ((updateOther p v23 60 4 .x6 .x18 used (by decide) (by decide) (by decide)).trans ((updateOther p u 56 4 .x5 .x18 cap (by decide) (by decide) (by decide)).trans h.list)) skip third
  let v26 := update p v25 68 2 .x21 (skip+used)
  obtain ⟨run26,f26⟩ := step68 (env := env) e f25 skip used (updateHit p v24 64 4 .x21 skip (by decide)) ((updateOther p v24 64 4 .x21 .x6 skip (by decide) (by decide) (by decide)).trans (updateHit p v23 60 4 .x6 used (by decide)))
  let v27 := update p v26 70 4 .x5 (cap-(skip+used))
  obtain ⟨run27,f27⟩ := step70 (env := env) e f26 cap (skip+used) ((updateOther p v25 68 2 .x21 .x5 (skip+used) (by decide) (by decide) (by decide)).trans ((updateOther p v24 64 4 .x21 .x5 skip (by decide) (by decide) (by decide)).trans ((updateOther p v23 60 4 .x6 .x5 used (by decide) (by decide) (by decide)).trans (updateHit p u 56 4 .x5 cap (by decide))))) (updateHit p v25 68 2 .x21 (skip+used) (by decide))
  let v28 := update p v27 74 2 .x7 4096
  obtain ⟨run28,f28⟩ := step74 (env := env) e f27
  let v29 := update p v28 76 4 .x7 2112
  obtain ⟨run29,f29⟩ := step76 (env := env) e f28 (updateHit p v27 74 2 .x7 4096 (by decide))
  have pos : skip+used = BitVec.ofNat 64 off := h.log.position
  refine ⟨v29,((((((run23.append run24).append run25).append run26).append run27).append run28).append run29),⟨⟨f29,
    ((updateOther p v28 76 4 .x7 .x9 2112 (by decide) (by decide) (by decide)).trans ((updateOther p v27 74 2 .x7 .x9 4096 (by decide) (by decide) (by decide)).trans ((updateOther p v26 70 4 .x5 .x9 (cap-(skip+used)) (by decide) (by decide) (by decide)).trans ((updateOther p v25 68 2 .x21 .x9 (skip+used) (by decide) (by decide) (by decide)).trans ((updateOther p v24 64 4 .x21 .x9 skip (by decide) (by decide) (by decide)).trans ((updateOther p v23 60 4 .x6 .x9 used (by decide) (by decide) (by decide)).trans ((updateOther p u 56 4 .x5 .x9 cap (by decide) (by decide) (by decide)).trans h.ctx))))))),
    ((updateOther p v28 76 4 .x7 .x18 2112 (by decide) (by decide) (by decide)).trans ((updateOther p v27 74 2 .x7 .x18 4096 (by decide) (by decide) (by decide)).trans ((updateOther p v26 70 4 .x5 .x18 (cap-(skip+used)) (by decide) (by decide) (by decide)).trans ((updateOther p v25 68 2 .x21 .x18 (skip+used) (by decide) (by decide) (by decide)).trans ((updateOther p v24 64 4 .x21 .x18 skip (by decide) (by decide) (by decide)).trans ((updateOther p v23 60 4 .x6 .x18 used (by decide) (by decide) (by decide)).trans ((updateOther p u 56 4 .x5 .x18 cap (by decide) (by decide) (by decide)).trans h.list))))))),
    ((updateOther p v28 76 4 .x7 .x19 2112 (by decide) (by decide) (by decide)).trans ((updateOther p v27 74 2 .x7 .x19 4096 (by decide) (by decide) (by decide)).trans ((updateOther p v26 70 4 .x5 .x19 (cap-(skip+used)) (by decide) (by decide) (by decide)).trans ((updateOther p v25 68 2 .x21 .x19 (skip+used) (by decide) (by decide) (by decide)).trans ((updateOther p v24 64 4 .x21 .x19 skip (by decide) (by decide) (by decide)).trans ((updateOther p v23 60 4 .x6 .x19 used (by decide) (by decide) (by decide)).trans ((updateOther p u 56 4 .x5 .x19 cap (by decide) (by decide) (by decide)).trans h.index))))))),h.log⟩,
    ((updateOther p v28 76 4 .x7 .x20 2112 (by decide) (by decide) (by decide)).trans ((updateOther p v27 74 2 .x7 .x20 4096 (by decide) (by decide) (by decide)).trans ((updateOther p v26 70 4 .x5 .x20 (cap-(skip+used)) (by decide) (by decide) (by decide)).trans ((updateOther p v25 68 2 .x21 .x20 (skip+used) (by decide) (by decide) (by decide)).trans ((updateOther p v24 64 4 .x21 .x20 skip (by decide) (by decide) (by decide)).trans ((updateOther p v23 60 4 .x6 .x20 used (by decide) (by decide) (by decide)).trans ((updateOther p u 56 4 .x5 .x20 cap (by decide) (by decide) (by decide)).trans h.handle))))))),?_,?_,(updateHit p v28 76 4 .x7 2112 (by decide))⟩⟩
  · exact ((updateOther p v28 76 4 .x7 .x21 2112 (by decide) (by decide) (by decide)).trans ((updateOther p v27 74 2 .x7 .x21 4096 (by decide) (by decide) (by decide)).trans ((updateOther p v26 70 4 .x5 .x21 (cap-(skip+used)) (by decide) (by decide) (by decide)).trans (updateHit p v25 68 2 .x21 (skip+used) (by decide))))).trans (congrArg some pos)
  · exact ((updateOther p v28 76 4 .x7 .x5 2112 (by decide) (by decide) (by decide)).trans ((updateOther p v27 74 2 .x7 .x5 4096 (by decide) (by decide) (by decide)).trans (updateHit p v26 70 4 .x5 (cap-(skip+used)) (by decide)))).trans (congrArg (fun x => some (cap-x)) pos)

theorem full_linux (e : Loaded c l p s)
    (h : Selected c p s w past i off fd u)
    (fit : ¬ off+2112 ≤ p.extent) :
    ∃ t, Segment (engine c p env) p.ret u (roomPlan p .linuxRV) t ∧
      LoopState c p s w past i off 178 t := by
  obtain ⟨v,run,f⟩ := capacity_linux (env := env) e h
  have test : zopz0zI_u (BitVec.ofNat 64 p.extent - BitVec.ofNat 64 off) 2112 = true := by
    simp only [zopz0zI_u,Sail.BitVec.toNatInt,h.log.remaining e.geometry]
    simp
    <;> omega
  obtain ⟨edge,ready⟩ := take80 (env := env) e f.toAt _ f.avail _ f.required test
  have same := branchOther p v 80 4 178 true
  exact ⟨_,run.append edge,⟨ready,
    (same .x9 (by decide) (by decide)).trans f.ctx,
    (same .x18 (by decide) (by decide)).trans f.list,
    (same .x19 (by decide) (by decide)).trans f.index,f.log⟩⟩

theorem space_linux (e : Loaded c l p s)
    (h : Selected c p s w past i off fd u)
    (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine c p env) p.ret u (roomPlan p .linuxRV) t ∧
      Space c p s w past i off fd t := by
  obtain ⟨v,run,f⟩ := capacity_linux (env := env) e h
  have test : zopz0zI_u (BitVec.ofNat 64 p.extent - BitVec.ofNat 64 off) 2112 = false := by
    simp only [zopz0zI_u,Sail.BitVec.toNatInt,h.log.remaining e.geometry]
    simp
    <;> omega
  obtain ⟨edge,ready⟩ := skip80 (env := env) e f.toAt _ f.avail _ f.required test
  have same := branchOther p v 80 4 84 false
  exact ⟨_,run.append edge,⟨⟨ready,
    (same .x9 (by decide) (by decide)).trans f.ctx,
    (same .x18 (by decide) (by decide)).trans f.list,
    (same .x19 (by decide) (by decide)).trans f.index,f.log⟩,(same .x20 (by decide) (by decide)).trans f.handle,fit,
    (same .x21 (by decide) (by decide)).trans f.cursor⟩⟩


end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
