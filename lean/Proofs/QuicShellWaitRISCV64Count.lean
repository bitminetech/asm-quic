import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Convert
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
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




open Quic.ShellWait (delay)




open Quic.ShellWait (Resources)


def Prefix (c : Layout) (w : Resources) (i : Nat) (t : RAMMachine) :=
  ∀ j (lt : j < i) (hj : j < w.sockets.length),
    Wait.Row .linux (word t) (dword t) (plus c.stack (112+8*j)) w.sockets[j]

structure Loop (c : Layout) (p : Key) (s : RAMMachine) (w : Resources) (us i pos : Nat)
    (t : RAMMachine) : Prop extends At c p s t 13 pos where
  arg : t.regs.get? .x9 = some p.arg
  timed : Timeout c us t
  count : t.regs.get? .x19 = some (BitVec.ofNat 64 w.sockets.length)
  idx : t.regs.get? .x20 = some (BitVec.ofNat 64 i)
  rows : Prefix c w i t

theorem loadCount (e : Loaded c l p s) (f : At c p s t 13 114)
    (src : t.regs.get? .x9 = some p.arg) (d : Word)
    (initial : word s (c.physical (p.arg+8)) = d) :
    Segment (engine c p) p.ret t [cpu .wait .linuxRV p 114 4 (.buffer .read 8 8)]
      (update p t 114 4 .x19 d) ∧ At c p s (update p t 114 4 .x19 d) 13 118 := by
  refine regStep e f (by decide) (by decide) (decoded114 e f) _ _ (by decide)
    (by decide) (by decide) ?_ ?_
  · let u := stage p t 114 4
    have fu := f.toSaved.nextPC 114 4
    have src' := read9 u _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans src)
    have aligned : AlignedWord 8 := by unfold AlignedWord;decide
    have grant := e.contextRead u fu.stable 8 aligned
    have cell := e.cells 8 aligned
    change word s (c.physical (plus p.arg 8)) = d at initial
    rw [readInput e fu cell.1 cell.2,initial] at grant
    change (execute_LOAD 8 (r 9) (r 19) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write19 u d)
    exact grantRead e fu.stable _ src' grant (alignedOffset _ 8 e.geometry.aligned (by decide))
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 114 (by decide)]
    unfold observeAt
    simp only [src];rfl

theorem count (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    (h : At c p s u 13 114) (arg : u.regs.get? .x9 = some p.arg)
    (us : Nat) (time : Timeout c us u) :
    ∃ t, Segment (engine c p) p.ret u (Wait.countPlan p .linuxRV) t ∧
      Loop c p s w us 0 120 t := by
  let n := BitVec.ofNat 64 w.sockets.length
  obtain ⟨first,f⟩ := loadCount e h arg n (Option.some.inj input.count)
  let a := update p u 114 4 .x19 n
  obtain ⟨second,g⟩ := step118 e f
  refine ⟨_,first.append second,⟨g,?_,?_,?_,updateHit _ _ _ _ _ _ (by decide),fun i lt => False.elim (Nat.not_lt_zero i lt)⟩⟩
  · exact (updateOther p a 118 2 .x20 .x9 0 (by decide) (by decide) (by decide)).trans
      ((updateOther p u 114 4 .x19 .x9 n (by decide) (by decide) (by decide)).trans arg)
  · exact ⟨time.1,time.2⟩
  · exact (updateOther p a 118 2 .x20 .x19 0 (by decide) (by decide) (by decide)).trans
      (updateHit p u 114 4 .x19 n (by decide))

end Quic.ShellTime.RISCV64.WaitProof
