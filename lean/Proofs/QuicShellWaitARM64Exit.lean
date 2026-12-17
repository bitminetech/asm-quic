import Proofs.QuicShellWaitARM64Finish

import Proofs.QuicShellWaitFlow

namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64



variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem exit_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Stable .linux p s u) (pos : u.pc = plus p.entry 208) :
    Executes (engine .linux p) p.ret u [] (Wait.finishPath .linuxArm p)
      (Wait.Exit (model .linux) p s) := by
  let t1 := opd2800000 u
  have ev : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 208,4,[]⟩ := by simp only [observe,pos]
  have loc : t1.pc = plus p.entry 212 := by
    change u.pc+4 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u (Wait.successPlan p .linuxArm) t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨52,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pos h.live (by intro eq; cases eq) ?_) ev
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable loc
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read8 x = _
  rw [mem]
  exact h.broad.outside x (fun hit => away (.inl (.inl hit)))

theorem exit_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Stable .macos p s u) (pos : u.pc = plus p.entry 160) :
    Executes (engine .macos p) p.ret u [] (Wait.finishPath .macosArm p)
      (Wait.Exit (model .macos) p s) := by
  let t1 := opd2800000 u
  have ev : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 160,4,[]⟩ := by simp only [observe,pos]
  have loc : t1.pc = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u (Wait.successPlan p .macosArm) t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨40,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pos h.live (by intro eq; cases eq) ?_) ev
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable loc
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read8 x = _
  rw [mem]
  exact h.broad.outside x (fun hit => away (.inl (.inl hit)))

theorem exit_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Stable .windows p s u) (pos : u.pc = plus p.entry 176) :
    Executes (engine .windows p) p.ret u [] (Wait.finishPath .windowsArm p)
      (Wait.Exit (model .windows) p s) := by
  let t1 := opd2800000 u
  have ev : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 176,4,[]⟩ := by simp only [observe,pos]
  have loc : t1.pc = plus p.entry 180 := by
    change u.pc+4 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u (Wait.successPlan p .windowsArm) t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨44,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pos h.live (by intro eq; cases eq) ?_) ev
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable loc
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read8 x = _
  rw [mem]
  exact h.broad.outside x (fun hit => away (.inl (.inl hit)))

end Quic.ShellTime.ARM64.WaitProof
