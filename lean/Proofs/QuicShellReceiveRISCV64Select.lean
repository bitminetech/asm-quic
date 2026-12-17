import Proofs.QuicShellReceiveRISCV64Branches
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

theorem contextWord (e : Loaded c l p s) (i : Nat) (ok : AlignedWord i) :
    mappedBytes c.mapping (plus p.arg i) 8 = word s (c.physical (plus p.arg i)) := by
  have same (j : Nat) (hj : j < 8) :
      c.mapping.byteAt (plus (plus p.arg i) j) =
        read s (plus (c.physical (plus p.arg i)) j) := by
    have hit := offset_in e.geometry.buffer (inside_offset e.geometry.buffer
      (d := i) (w := 8) ok.1 (by decide)) hj
    rw [← e.linear i ok j hj]
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [(e.contextBacking (plus (plus p.arg i) j) hit).2]
    rfl
  simp only [mappedBytes,BitVec.add_assoc]
  unfold word
  have zero : c.mapping.byteAt (plus p.arg i) = read s (c.physical (plus p.arg i)) := by simpa [plus] using same 0 (by decide)
  erw [same 7 (by decide),same 6 (by decide),same 5 (by decide),same 4 (by decide),same 3 (by decide),same 2 (by decide),same 1 (by decide),zero]
  rfl

structure Selected (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : RAMMachine) : Prop
    extends LoopState c p s w past i off 56 t where
  handle : t.regs.get? .x20 = some fd

theorem step34 (e : Loaded c l p s) (f : At c p s t 13 34)
    (src : t.regs.get? .x9 = some p.arg) (value : Word)
    (word : mappedBytes c.mapping (p.arg+8) 8 = value) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 34 4 (.buffer .read 8 8)]
      (update p t 34 4 .x5 value) ∧
    At c p s (update p t 34 4 .x5 value) 13 38 := by
  refine regStep e f (by decide) (by decide) (decoded34 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 34 4
    have fu := f.toSaved.nextPC 34 4
    have src' := read9 u _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 9) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u value)
    change (vmem_read (r 9) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [← word]
      exact e.contextRead u fu.stable 8 (by exact ⟨by decide,by decide⟩)
    · exact alignedOffset _ _ e.geometry.aligned (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 34 (by decide)]
    change (do let x ← t.regs.get? .x9
               pure (⟨plus p.entry 34,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem step42 (e : Loaded c l p s) (f : At c p s t 13 42)
     :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 42 4 .none]
      (update p t 42 4 .x6 40) ∧
    At c p s (update p t 42 4 .x6 40) 13 46 := by
  refine regStep e f (by decide) (by decide) (decoded42 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 42 4
    exact add_immediate 40 (r 0) (r 6) 0 rfl (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 42 (by decide)]
    rfl

theorem step46 (e : Loaded c l p s) (f : At c p s t 13 46)
    (x y : Word) (hx : t.regs.get? .x19 = some x)
    (hy : t.regs.get? .x6 = some y) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 46 4 .none]
      (update p t 46 4 .x5 (x*y)) ∧
    At c p s (update p t 46 4 .x5 (x*y)) 13 50 := by
  refine regStep e f (by decide) (by decide) (decoded46 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 46 4
    have rx := read19 u x ((read_put_other _ .nextPC .x19 _ (by decide)).trans hx)
    have ry := read6 u y ((read_put_other _ .nextPC .x6 _ (by decide)).trans hy)
    exact executeMul u (r 19) (r 6) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 46 (by decide)]
    rfl

theorem step50 (e : Loaded c l p s) (f : At c p s t 13 50)
    (x y : Word) (hx : t.regs.get? .x5 = some x)
    (hy : t.regs.get? .x9 = some y) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 50 2 .none]
      (update p t 50 2 .x5 (x+y)) ∧
    At c p s (update p t 50 2 .x5 (x+y)) 13 52 := by
  refine regStep e f (by decide) (by decide) (decoded50 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 50 2
    have rx := read5 u x ((read_put_other _ .nextPC .x5 _ (by decide)).trans hx)
    have ry := read9 u y ((read_put_other _ .nextPC .x9 _ (by decide)).trans hy)
    exact executeAdd u (r 5) (r 9) (r 5) x y rx ry _ (write5 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 50 (by decide)]
    rfl

theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    id*40+arg+16#64 = plus arg (16+40 * id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rw [BitVec.add_comm _ arg]
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

theorem step52 (e : Loaded c l p s) (f : At c p s t 13 52)
    (id : Word) (small : id.toNat < 4)
    (src : t.regs.get? .x5 = some (id*40+p.arg)) (value : Word)
    (word : mappedBytes c.mapping (plus p.arg (16+40 * id.toNat)) 8 = value) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 52 4 (.buffer .read (16+40 * id.toNat) 8)]
      (update p t 52 4 .x20 value) ∧
    At c p s (update p t 52 4 .x20 value) 13 56 := by
  refine regStep e f (by decide) (by decide) (decoded52 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 52 4
    have fu := f.toSaved.nextPC 52 4
    have src' := read5 u _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans src)
    change (execute_LOAD 16 (r 5) (r 20) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write20 u value)
    change (vmem_read (r 5) (16#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [indexAddr _ _ small,← word]
      exact e.contextRead _ fu.stable _ ⟨by omega,by omega⟩
    · rw [indexAddr _ _ small]
      exact alignedOffset _ _ e.geometry.aligned (by omega)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 52 (by decide)]
    change (do let x ← t.regs.get? .x5
               pure (⟨plus p.entry 52,4,[(.read,x+16,8)]⟩ : Event)) = _
    rw [src]
    simp [Operand.data]
    exact indexAddr _ _ small

theorem endTest_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    (h : LoopState c p s w past i off 34 t)
    (ord : i = w.sockets.length) :
    ∃ u, Segment (engine c p env) p.ret t (testPlan p .linuxRV) u ∧
      LoopState c p s w past i off 178 u := by
  let size := BitVec.ofNat 64 w.sockets.length
  have val : mappedBytes c.mapping (p.arg+8) 8 = size :=
    (contextWord e 8 ⟨by decide,rfl⟩).trans (Option.some.inj input.count)
  let v := update p t 34 4 .x5 size
  obtain ⟨r1,f⟩ := step34 (env := env) e h.toAt h.ctx size val
  have sz := updateHit p t 34 4 .x5 size (by decide)
  have keep (q : Register) (a : q ≠ .PC) (b : q ≠ .nextPC) (d : q ≠ .x5) :
      (branch p v 38 4 178 true).regs.get? q = t.regs.get? q :=
    (branchOther p v 38 4 178 true q a b).trans (updateOther p t 34 4 .x5 q size a d b)
  have idx := (updateOther p t 34 4 .x5 .x19 size (by decide) (by decide) (by decide)).trans h.index
  have check : zopz0zKzJ_u (BitVec.ofNat 64 i) size = true := by
    have small := input.valid.1
    simp [size,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    <;> omega
  obtain ⟨r2,f2⟩ := take38 (env := env) e f _ idx _ sz check
  exact ⟨_,r1.append r2,f2,(keep _ (by decide) (by decide) (by decide)).trans h.ctx,
    (keep _ (by decide) (by decide) (by decide)).trans h.list,
    (keep _ (by decide) (by decide) (by decide)).trans h.index,h.log⟩

theorem liveTest_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    (h : LoopState c p s w past i off 34 t)
    (ord : i < w.sockets.length) :
    ∃ u, Segment (engine c p env) p.ret t (testPlan p .linuxRV) u ∧
      LoopState c p s w past i off 42 u := by
  let size := BitVec.ofNat 64 w.sockets.length
  have val : mappedBytes c.mapping (p.arg+8) 8 = size :=
    (contextWord e 8 ⟨by decide,rfl⟩).trans (Option.some.inj input.count)
  let v := update p t 34 4 .x5 size
  obtain ⟨r1,f⟩ := step34 (env := env) e h.toAt h.ctx size val
  have sz := updateHit p t 34 4 .x5 size (by decide)
  have keep (q : Register) (a : q ≠ .PC) (b : q ≠ .nextPC) (d : q ≠ .x5) :
      (branch p v 38 4 42 false).regs.get? q = t.regs.get? q :=
    (branchOther p v 38 4 42 false q a b).trans (updateOther p t 34 4 .x5 q size a d b)
  have idx := (updateOther p t 34 4 .x5 .x19 size (by decide) (by decide) (by decide)).trans h.index
  have check : zopz0zKzJ_u (BitVec.ofNat 64 i) size = false := by
    have small := input.valid.1
    simp [size,zopz0zKzJ_u,Sail.BitVec.toNatInt]
    <;> omega
  obtain ⟨r2,f2⟩ := skip38 (env := env) e f _ idx _ sz check
  exact ⟨_,r1.append r2,f2,(keep _ (by decide) (by decide) (by decide)).trans h.ctx,
    (keep _ (by decide) (by decide) (by decide)).trans h.list,
    (keep _ (by decide) (by decide) (by decide)).trans h.index,h.log⟩

theorem select_linux (e : Loaded c l p s)
    (input : Inputs (platform .linuxRV) ((model c).reader s) p w)
    (h : LoopState c p s w past i off 42 u) (hit : w.sockets[i]? = some fd) :
    ∃ t, Segment (engine c p env) p.ret u (selectPlan p i .linuxRV) t ∧
      Selected c p s w past i off fd t := by
  have bound := input.valid.1
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  let id := BitVec.ofNat 64 i
  have nat : id.toNat = i := by unfold id;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have val : mappedBytes c.mapping (plus p.arg (16+40 * id.toNat)) 8 = fd := by
    rw [nat,contextWord e _ ⟨by omega,by omega⟩,← eq]
    exact Option.some.inj (input.handles i lt)
  let v19 := update p u 42 4 .x6 40
  obtain ⟨run19,f19⟩ := step42 (env := env) e h.toAt
  let v20 := update p v19 46 4 .x5 (id*40)
  obtain ⟨run20,f20⟩ := step46 (env := env) e f19 id 40 ((updateOther p u 42 4 .x6 .x19 40 (by decide) (by decide) (by decide)).trans h.index) (updateHit p u 42 4 .x6 40 (by decide))
  let v21 := update p v20 50 2 .x5 (id*40+p.arg)
  obtain ⟨run21,f21⟩ := step50 (env := env) e f20 (id*40) p.arg (updateHit p v19 46 4 .x5 (id*40) (by decide)) ((updateOther p v19 46 4 .x5 .x9 (id*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 42 4 .x6 .x9 40 (by decide) (by decide) (by decide)).trans h.ctx))
  let v22 := update p v21 52 4 .x20 fd
  obtain ⟨run22,f22⟩ := step52 (env := env) e f21 id (by omega) (updateHit p v20 50 2 .x5 (id*40+p.arg) (by decide)) fd val
  rw [nat] at run22
  have joined := (((run19.append run20).append run21).append run22)
  exact ⟨v22,joined,⟨⟨f22,
    ((updateOther p v21 52 4 .x20 .x9 fd (by decide) (by decide) (by decide)).trans ((updateOther p v20 50 2 .x5 .x9 (id*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v19 46 4 .x5 .x9 (id*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 42 4 .x6 .x9 40 (by decide) (by decide) (by decide)).trans h.ctx)))),
    ((updateOther p v21 52 4 .x20 .x18 fd (by decide) (by decide) (by decide)).trans ((updateOther p v20 50 2 .x5 .x18 (id*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v19 46 4 .x5 .x18 (id*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 42 4 .x6 .x18 40 (by decide) (by decide) (by decide)).trans h.list)))),
    ((updateOther p v21 52 4 .x20 .x19 fd (by decide) (by decide) (by decide)).trans ((updateOther p v20 50 2 .x5 .x19 (id*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v19 46 4 .x5 .x19 (id*40) (by decide) (by decide) (by decide)).trans ((updateOther p u 42 4 .x6 .x19 40 (by decide) (by decide) (by decide)).trans h.index)))),h.log⟩,(updateHit p v21 52 4 .x20 fd (by decide))⟩⟩

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
