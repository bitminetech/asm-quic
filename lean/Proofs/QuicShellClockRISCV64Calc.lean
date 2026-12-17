import Proofs.QuicShellClockRISCV64Sample
import Proofs.QuicShellClockMicros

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



theorem Saved.output (e : Loaded c l p s) (h : Saved c p s t 13)
    (d : Nat) (fit : AlignedWord d) (v : Word) :
    Saved c p s (patchWord t (c.physical (plus p.arg d)) v) 13 := by
  have insideCell : inside (p.buffer .clock) (plus p.arg d) 8 :=
    inside_offset e.geometry.buffer fit.1 (by decide)
  have hit (i : Nat) (hi : i < 8) :
      (p.buffer .clock).Contains (plus (plus p.arg d) i) :=
    offset_in e.geometry.buffer insideCell hi
  refine ⟨h.stable.write _ _ ?_,?_,?_⟩
  · intro i hi
    rw [← e.linear d fit i hi]
    exact e.outputsSafe _ (hit i hi)
  · intro k hk j hj
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.saved k hk j hj
    intro i hi eq
    have same := BitVec.eq_of_toNat_eq eq
    apply e.disjoint _ (hit i hi)
    rw [e.linear d fit i hi]
    change c.frame.Contains (c.physical (plus p.arg d) + BitVec.ofNat 64 i)
    rw [← same]; exact stackByte e k hk j hj
  · intro x away
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.frame x away
    intro i hi eq
    exact away (.inr ⟨_,hit i hi,(e.linear d fit i hi).trans (BitVec.eq_of_toNat_eq eq).symm⟩)

theorem preserveNow (e : Loaded c l p s) (t : RAMMachine) (v : Word) :
    word (patchWord t (c.physical (p.arg+8)) v) (c.physical p.arg) =
      word t (c.physical p.arg) := by
  apply wordCongr
  intro i hi
  apply patchWord_outside
  intro j hj eq
  have same := BitVec.eq_of_toNat_eq eq
  have first := e.linear 0 (by unfold AlignedWord;decide) i hi
  have second := e.linear 8 (by unfold AlignedWord;decide) j hj
  have a : plus p.arg 0 = p.arg := by simp [plus]
  rw [a] at first
  have next : plus (plus p.arg 8) j = plus p.arg (8+j) := by
    unfold plus;rw [BitVec.add_assoc,BitVec.ofNat_add]
  rw [next] at second
  have alias := e.injective _ _ (Clock.inBuffer e.geometry (i := i) (by omega))
    (Clock.inBuffer e.geometry (i := 8+j) (by omega)) (first.trans (same.trans second.symm))
  have clash := congrArg BitVec.toNat alias
  rw [Clock.bufferOffset e.geometry (by omega),Clock.bufferOffset e.geometry (by omega)] at clash
  omega

theorem step50 (e : Loaded c l p s) (f : At c p s t 13 50) (v : Word)
    (seen : Holds t (plus c.stack 112) v) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 50 2 (.frame .read 112 8)] (update p t 50 2 .x5 v) ∧
    At c p s (update p t 50 2 .x5 v) 13 52 := by
  let u := stage p t 50 2
  have fu := f.toSaved.nextPC 50 2
  have sp : u.regs.get? .x2 = some (p.frame .clock .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.restore u fu.stable 112 (by decide) (by decide) v seen
  refine regStep e f (by decide) (by decide) (decoded50 e f) _ _ (by decide) (by decide) (by decide) ?_ ?_
  · change (execute_LOAD 112 (r 2) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u v)
    exact grantRead e fu.stable _ (read2 _ _ sp) grant
      (alignedOffset _ 112 (stackAlign e.geometry) (by decide))
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 50 (by decide)]
    unfold observeAt
    simp only [f.sp];rfl

theorem step52 (e : Loaded c l p s) (f : At c p s t 13 52) (v : Word)
    (seen : Holds t (plus c.stack 120) v) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 52 2 (.frame .read 120 8)] (update p t 52 2 .x6 v) ∧
    At c p s (update p t 52 2 .x6 v) 13 54 := by
  let u := stage p t 52 2
  have fu := f.toSaved.nextPC 52 2
  have sp : u.regs.get? .x2 = some (p.frame .clock .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.restore u fu.stable 120 (by decide) (by decide) v seen
  refine regStep e f (by decide) (by decide) (decoded52 e f) _ _ (by decide) (by decide) (by decide) ?_ ?_
  · change (execute_LOAD 120 (r 2) (r 6) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write6 u v)
    exact grantRead e fu.stable _ (read2 _ _ sp) grant
      (alignedOffset _ 120 (stackAlign e.geometry) (by decide))
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 52 (by decide)]
    unfold observeAt
    simp only [f.sp];rfl

theorem step100 (e : Loaded c l p s) (f : At c p s t 13 100) (v : Word)
    (seen : Holds t (plus c.stack 112) v) :
    Segment (engine c p) p.ret t [cpu .clock .linuxRV p 100 2 (.frame .read 112 8)] (update p t 100 2 .x5 v) ∧
    At c p s (update p t 100 2 .x5 v) 13 102 := by
  let u := stage p t 100 2
  have fu := f.toSaved.nextPC 100 2
  have sp : u.regs.get? .x2 = some (p.frame .clock .linuxRV) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.restore u fu.stable 112 (by decide) (by decide) v seen
  refine regStep e f (by decide) (by decide) (decoded100 e f) _ _ (by decide) (by decide) (by decide) ?_ ?_
  · change (execute_LOAD 112 (r 2) (r 5) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write5 u v)
    exact grantRead e fu.stable _ (read2 _ _ sp) grant
      (alignedOffset _ 112 (stackAlign e.geometry) (by decide))
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt p.entry 100 (by decide)]
    unfold observeAt
    simp only [f.sp];rfl

end Quic.ShellTime.RISCV64.ClockProof
