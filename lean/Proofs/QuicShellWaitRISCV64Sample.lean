import Proofs.QuicShellWaitRISCV64Query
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



open Quic.ShellWait (Resources)

def FirstLinux (c : Layout) (p : Key) (s : RAMMachine) (w : Resources)
    (sample : Monotonic .linux) (t : RAMMachine) :=
  At c p s t 13 48 ∧ t.regs.get? .x9 = some p.arg ∧ t.regs.get? .x18 = some w.deadline ∧
    TimespecBytes c t sample.answer

theorem monoLinux (e : Loaded c l p s) {w : Resources} (input : Wait.Inputs (model c) p s w)
    (sample : Monotonic .linux) :
    Wait.Block (model c) p s ⟨.monotonic,sample.answer⟩
      (Wait.beginPlan p .linuxRV ++ Wait.monoPlan p .linuxRV ++ Wait.monoTestPlan p .linuxRV)
      (fun t => if sample.read.isSome then FirstLinux c p s w sample t else At c p s t 13 180) := by
  intro cs ys post resume
  obtain ⟨z,init,sz⟩ := armed e input
  obtain ⟨t,query,f,ready,num,dst,pt,dl⟩ := monoQuery e sz.toAt sz.arg w.deadline sz.deadline
  have gate := syscall e f.stable f.pc (by decide)
  have early := localPC e (by decide) f.pc
  refine (init.append query).thenRun (ys := .native (some ⟨plus p.entry 42,4,[]⟩) .kernel .monotonic ::
    (Wait.monoTestPlan p .linuxRV ++ ys)) ?_
  cases sample with
  | linux ts bound =>
    refine .invoke early gate ready (timePossible e f.pc ts num dst) ?_
    intro v r
    change Reply c p t (.time ts) v at r
    obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun no => False.elim (no num))
    change x = 0 at eq
    subst x
    have ptr := (keep .x9 (by decide) (by decide) (by decide)).trans pt
    have d := (keep .x18 (by decide) (by decide) (by decide)).trans dl
    obtain ⟨check,hz⟩ := skip46 e after 0 hx (by decide)
    apply check.thenRun
    apply resume
    exact show FirstLinux c p s w (.linux ts bound) (branch p v 46 2 48 false) from
      ⟨hz,(branchOther _ _ _ _ _ _ .x9 (by decide) (by decide)).trans ptr,
        (branchOther _ _ _ _ _ _ .x18 (by decide) (by decide)).trans d,r.timespec⟩
  | error code err =>
    refine .invoke early gate ready (failedPossible f.pc code) ?_
    intro v r
    change Reply c p t (.failure code) v at r
    obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun no => False.elim (no num))
    change x = code at eq
    subst x
    have nonzero : code ≠ 0 := by intro h; subst code; contradiction
    obtain ⟨check,hz⟩ := take46 e after code hx (by simp;exact nonzero)
    exact check.thenRun (resume _ hz)

end Quic.ShellTime.RISCV64.WaitProof
