import Proofs.QuicShellClockRISCV64Test
import Proofs.QuicShellClockFlow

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



def FirstLinux (c : Layout) (p : Key) (s : RAMMachine) (now : Word) (t : RAMMachine) :=
  At c p s t 13 50 ∧ t.regs.get? .x9 = some p.arg ∧
    ∃ sample : Timespec, Holds t (plus c.stack 112) sample.seconds ∧
      Holds t (plus c.stack 120) (BitVec.ofNat 64 sample.nanos.val) ∧ now = BitVec.ofNat 64 sample.micros

def SecondLinux (c : Layout) (p : Key) (s : RAMMachine) (now unix : Word) (t : RAMMachine) :=
  At c p s t 13 100 ∧ t.regs.get? .x9 = some p.arg ∧
    word t (c.physical p.arg) = now ∧ Holds t (plus c.stack 112) unix


theorem timeKeep (e : Loaded c l p s) {sample : Timespec} (r : Reply c p t (.time sample) u)
    (num : (args t).number = 113) : word u (c.physical p.arg) = word t (c.physical p.arg) := by
  apply wordCongr
  intro i hi
  apply r.outside
  rw [writes,num,if_pos rfl]
  have start : plus p.arg 0 = p.arg := by simp [plus]
  have lin := e.linear 0 (by unfold AlignedWord;decide) i hi
  rw [start] at lin
  have mem := e.disjoint _ (Clock.inBuffer e.geometry (i := i) (by omega))
  rw [lin] at mem
  intro h
  have off := Quic.HeapAlloc.Registered.offset_nat e.stackValid (d := 112) (w := 16)
    (by change 112+16 ≤ 128;decide) (by decide)
  change (plus c.stack 112).toNat = c.stack.toNat + 112 at off
  apply mem
  change c.stack.toNat ≤ _ ∧ _ < c.stack.toNat+128
  change (plus c.stack 112).toNat ≤ (plus (c.physical p.arg) i).toNat ∧
    (plus (c.physical p.arg) i).toNat < (plus c.stack 112).toNat+16 at h
  omega

theorem monoLinux (e : Loaded c l p s)
    (sample : Monotonic .linux) :
    Clock.Block (model c) p s ⟨.monotonic,sample.answer⟩
      (Clock.beginPlan p .linuxRV ++ Clock.monoPlan p .linuxRV ++ Clock.monoTestPlan p .linuxRV)
      (Clock.check (model c) (fun t => At c p s t 13 152) (FirstLinux c p s) sample.read) := by
  intro cs ys post resume

  obtain ⟨z,init,sz⟩ := prologue e
  obtain ⟨mv,ss⟩ := step28 e sz.toAt p.arg ((sz.regs .x10 (by decide)).trans e.arg)
  have arg := updateHit p z 28 2 .x9 p.arg (by decide)
  obtain ⟨t,query,f,ready,num,dst,pt,mem⟩ := monoQuery e ss arg
  have gate := syscall e f.stable f.pc (by decide)
  have early := localPC e (by decide) f.pc
  refine (init.append (mv.append query)).thenRun (ys := .native (some ⟨plus p.entry 38,4,[]⟩) .kernel .monotonic ::
    (Clock.monoTestPlan p .linuxRV ++ ys)) ?_
  cases sample with
  | linux ts bound =>
    refine .invoke early gate ready (timePossible e f.pc ts num dst) ?_
    intro v r
    change Reply c p t (.time ts) v at r
    obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun no => False.elim (no num))
    change x = 0 at eq
    subst x
    have ptr := (keep .x9 (by decide) (by decide) (by decide)).trans pt
    obtain ⟨z,check,hz,pcz,same⟩ := monoOK e after ptr hx
    obtain ⟨secs,nanos⟩ := r.timespec
    apply check.thenRun
    apply resume z
    refine ⟨hz,pcz,ts,?_,?_,rfl⟩
    · intro i hi;rw [same];exact secs i hi
    · intro i hi;rw [same];exact nanos i hi
  | error code err =>
    refine .invoke early gate ready (failedPossible f.pc code) ?_
    intro v r
    change Reply c p t (.failure code) v at r
    obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun no => False.elim (no num))
    change x = code at eq
    subst x
    have ptr := (keep .x9 (by decide) (by decide) (by decide)).trans pt
    obtain ⟨z,check,hz,pcz,same⟩ := monoFailed e after ptr code hx err
    exact check.thenRun (resume z hz)

theorem wallLinux (e : Loaded c l p s)
    (now : Word) (h : At c p s u 13 80 ∧ u.regs.get? .x9 = some p.arg)
    (kept : word u (c.physical p.arg) = now)
    (sample : Wall .linux) :
    Clock.Block (model c) p u ⟨.wall,sample.answer⟩
      ([cpu .clock .linuxRV p 80 2 .none,cpu .clock .linuxRV p 82 2 .none,cpu .clock .linuxRV p 84 4 .none] ++ Clock.wallPlan p .linuxRV ++ Clock.wallTestPlan p .linuxRV)
      (Clock.check (model c) (fun t => At c p s t 13 152) (SecondLinux c p s now) sample.read) := by
  intro cs ys post resume
  obtain ⟨t,query,f,ready,num,dst,pt,mem⟩ := wallQuery e h.1 h.2
  have gate := syscall e f.stable f.pc (by decide)
  have early := localPC e (by decide) f.pc
  refine query.thenRun (ys := .native (some ⟨plus p.entry 88,4,[]⟩) .kernel .wall ::
    (Clock.wallTestPlan p .linuxRV ++ ys)) ?_
  cases sample with
  | linux ts bound =>
    refine .invoke early gate ready (timePossible e f.pc ts num dst) ?_
    intro v r
    change Reply c p t (.time ts) v at r
    obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun no => False.elim (no num))
    change x = 0 at eq
    subst x
    have ptr := (keep .x9 (by decide) (by decide) (by decide)).trans pt
    obtain ⟨z,check,hz,pcz,same⟩ := wallOK e after ptr hx
    obtain ⟨secs,nanos⟩ := r.timespec
    apply check.thenRun
    apply resume z
    refine ⟨hz,pcz,?_,?_⟩
    · exact (wordCongr (t := z) (s := v) (fun _ _ => by rw [same])).trans
        ((timeKeep e r num).trans ((wordCongr (t := t) (s := u) (fun _ _ => by rw [mem])).trans kept))
    · intro i hi;rw [same];exact secs i hi
  | error code err =>
    refine .invoke early gate ready (failedPossible f.pc code) ?_
    intro v r
    change Reply c p t (.failure code) v at r
    obtain ⟨after,⟨x,hx,eq⟩,keep⟩ := replyState e f r (fun no => False.elim (no num))
    change x = code at eq
    subst x
    have ptr := (keep .x9 (by decide) (by decide) (by decide)).trans pt
    obtain ⟨z,check,hz,pcz,same⟩ := wallFailed e after ptr code hx err
    exact check.thenRun (resume z hz)

end Quic.ShellTime.RISCV64.ClockProof
