import Proofs.QuicRingTidyX86Registered
import Proofs.QuicRecordAtX86Baseline
import Proofs.QuicSpaceX86
import Proofs.QuicDropSpaceRecordsSimulation
import Proofs.QuicDropSpaceRecordsX86Init
import Proofs.QuicDropSpaceRecordsX86Turn
import Proofs.QuicDropSpaceRecordsX86Space
import Proofs.QuicDropSpaceRecordsX86Zero
import Proofs.QuicDropSpaceRecordsX86Final
import Proofs.QuicDropSpaceRecordsX86Return
import Proofs.QuicDropSpaceRecordsX86First
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Registered (Simulation Total runCorrect equalOfTotal)

theorem close (c : Call os) (s : Cpu) (h : Ready c c.a.r.count
    (progress c.a.data c.a.q c.a.r c.a.r.count) s) :
    ∃ t, Route c.a.b.base s (finish c.a.key) t ∧ Done c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) t := by
  have hr := (progressRing c.valid.layout c.a.data (Nat.le_refl _)).trans c.valid.ring
  obtain ⟨a,g,conf,pc⟩ := tested h hr (Nat.le_refl _)
  rw [if_pos (Nat.le_refl _)] at pc
  obtain ⟨u,p,ok,loc,slot⟩ := invokeSpace conf.toConfig pc
  obtain ⟨v,q,cleared,branch⟩ := zeroOutstanding ok loc slot
  have more :
      ∃ z, Route c.a.b.base v (if c.a.r.count = 0 then [] else events (tidyRows c.key) ++ tidyTrace c.key) z ∧
        Live c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) z ∧ z.rip = c.a.b.base+238 := by
    by_cases empty : c.a.r.count = 0
    · rw [if_pos empty] at branch
      rw [if_pos empty,tidy,if_pos empty]
      exact ⟨v,Route.done _,cleared.toLive,branch⟩
    · rw [if_neg empty] at branch
      rw [if_neg empty]
      exact invokeTidy cleared (by omega) branch
  obtain ⟨z,clean,live,ip⟩ := more
  obtain ⟨t,ret,post⟩ := finishReturn live ip
  have run := g.append (p.append (q.append (clean.append ret)))
  rw [List.append_assoc] at run
  dsimp only [Call.key] at run
  exact ⟨t,run,post⟩

theorem simulation (c : Call os) :
    Simulation c.a schedule (Route c.a.b.base) (Ready c) (Done c) c.s where
  append := Route.append
  init := beginLoop c
  turn := turn c
  exit := close c
  initCost := by change 12 ≤ 40;decide
  turnCost i _ := turnBound _ i
  exitCost := exitBound _

theorem total (os : OS) : Total (model os) := by
  intro raw
  let c : Call os := raw
  obtain ⟨t,route,post,cost⟩ := (simulation c).execute c.valid
  refine ⟨t,schedule.events c.a.key,⟨⟨route.until c.away,post.pc⟩,route,rfl,cost,post.abi,
    post.memory.frame,?_,?_,?_⟩⟩
  · exact congrArg some post.status
  · change (run c.a.data c.a.raw).2 = 0
    rw [runCorrect c.valid]
  · intro i hi
    have bytes := post.memory.state i hi
    dsimp only [c,model] at bytes ⊢
    exact bytes

theorem linux_equal : LinuxExpected :=
  equalOfTotal (model .linux) ⟨Quic.RecordAt.X86_64.linux_equal,Quic.Space.X86_64.linux_equal,
    Quic.RingTidy.Registered.linuxX86_equal⟩ (total .linux)
theorem windows_equal : WindowsExpected :=
  equalOfTotal (model .windows) ⟨Quic.RecordAt.X86_64.windows_equal,Quic.Space.X86_64.windows_equal,
    Quic.RingTidy.Registered.windowsX86_equal⟩ (total .windows)
theorem macos_equal : MacosExpected :=
  equalOfTotal (model .macos) ⟨Quic.RecordAt.X86_64.macos_equal,Quic.Space.X86_64.macos_equal,
    Quic.RingTidy.Registered.macosX86_equal⟩ (total .macos)

#print axioms linux_equal
#print axioms windows_equal
#print axioms macos_equal

end Quic.DropSpaceRecords.X86_64
