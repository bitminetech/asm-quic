import Proofs.QuicRingTidyARM64Registered
import Proofs.QuicRecordAtARM64Baseline
import Proofs.QuicDropSpaceRecordsARM64Setup
import Proofs.QuicDropSpaceRecordsARM64Turn
import Proofs.QuicDropSpaceRecordsARM64Zero
import Proofs.QuicDropSpaceRecordsARM64Final
import Proofs.QuicDropSpaceRecordsARM64Return

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 530000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}


theorem close (c : Call os) (s : State) (h : Ready c c.a.r.count
    (progress c.a.data c.a.q c.a.r c.a.r.count) s) :
    ∃ t, Route c.a.b s (finish c.a.key) t ∧ Done c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) t := by
  have hr := (progressRing c.valid.layout c.a.data (Nat.le_refl _)).trans c.valid.ring
  obtain ⟨a,g,conf,_,pc⟩ := tested h hr (Nat.le_refl _)
  rw [if_pos (Nat.le_refl _)] at pc
  obtain ⟨u,p,ok,loc,slot⟩ := invokeSpace conf pc
  obtain ⟨v,q,cleared,branch⟩ := zeroOutstanding ok loc slot
  have more :
      ∃ z, Route c.a.b v (if c.a.r.count = 0 then [] else tidyEvents c.a.key) z ∧
        Live c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) z ∧ z.pc = addr c.a.b.base 55 := by
    by_cases empty : c.a.r.count = 0
    · rw [if_pos empty] at branch
      rw [if_pos empty,tidy,if_pos empty]
      exact ⟨v,Route.id _ _,cleared.toLive,branch⟩
    · rw [if_neg empty] at branch
      rw [if_neg empty]
      exact invokeTidy cleared (by omega) branch
  obtain ⟨z,clean,live,ip⟩ := more
  obtain ⟨t,ret,post⟩ := finishReturn live ip
  exact ⟨t,g.append (p.append (q.append (clean.append ret))),post⟩

theorem simulation (c : Call os) :
    Simulation c.a schedule (Route c.a.b) (Ready c) (Done c) c.s where
  append := Route.append
  init := initialized c
  turn := turn c
  exit := close c
  initCost := by change 20 ≤ 40;decide
  turnCost i _ := turnBound _ i
  exitCost := exitBound _

theorem total (os : OS) : Total (model os) := by
  intro raw
  let c : Call os := raw
  obtain ⟨t,route,post,cost⟩ := (simulation c).execute c.valid
  refine ⟨t,schedule.events c.a.key,⟨⟨route.until c,post.pc⟩,route,rfl,cost,post.abi,
    post.memory.frame,?_,?_,?_⟩⟩
  · exact congrArg some post.status
  · change (run c.a.data c.a.raw).2 = 0
    rw [runCorrect c.valid]
  · intro i hi
    have bytes := post.memory.state i hi
    dsimp only [c,model] at bytes ⊢
    exact bytes

theorem linux_equal : LinuxExpected :=
  equalOfTotal (model .linux) ⟨Quic.RecordAt.ARM64.linux_equal,Quic.Space.ARM64.linux_equal,
    Quic.RingTidy.Registered.linuxArm64_equal⟩ (total .linux)
theorem windows_equal : WindowsExpected :=
  equalOfTotal (model .windows) ⟨Quic.RecordAt.ARM64.windows_equal,Quic.Space.ARM64.windows_equal,
    Quic.RingTidy.Registered.windowsArm64_equal⟩ (total .windows)
theorem macos_equal : MacosExpected :=
  equalOfTotal (model .macos) ⟨Quic.RecordAt.ARM64.macos_equal,Quic.Space.ARM64.macos_equal,
    Quic.RingTidy.Registered.macosArm64_equal⟩ (total .macos)

#print axioms linux_equal
#print axioms windows_equal
#print axioms macos_equal

end Quic.DropSpaceRecords.ARM64
