import Proofs.QuicShellWaitX86Finish

import Proofs.QuicShellWaitFlow

namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86



variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem exit_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Stable .linux p s u) (pos : u.rip = plus p.entry 191) :
    Executes (engine .linux p) p.ret u [] (Wait.finishPath .linuxX86 p)
      (Wait.Exit (model .linux) p s) := by
  let t1 := op31c0 u
  have ev : observe u ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 191,2,[]⟩ := by simp only [observe,pos]
  have loc : t1.rip = plus p.entry 193 := by
    change u.rip+2 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u (Wait.successPlan p .linuxX86) t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 191 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pos h.live ?_) ev
    rw [op31c0_eq u h.live]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable loc
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read x = _
  rw [mem]
  exact h.broad x (fun hit => away (.inl (.inl hit)))

theorem exit_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Stable .macos p s u) (pos : u.rip = plus p.entry 143) :
    Executes (engine .macos p) p.ret u [] (Wait.finishPath .macosX86 p)
      (Wait.Exit (model .macos) p s) := by
  let t1 := op31c0 u
  have ev : observe u ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 143,2,[]⟩ := by simp only [observe,pos]
  have loc : t1.rip = plus p.entry 145 := by
    change u.rip+2 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u (Wait.successPlan p .macosX86) t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 143 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pos h.live ?_) ev
    rw [op31c0_eq u h.live]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable loc
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read x = _
  rw [mem]
  exact h.broad x (fun hit => away (.inl (.inl hit)))

theorem exit_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Stable .windows p s u) (pos : u.rip = plus p.entry 156) :
    Executes (engine .windows p) p.ret u [] (Wait.finishPath .windowsX86 p)
      (Wait.Exit (model .windows) p s) := by
  let t1 := opb800000000 u
  have ev : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 156,5,[]⟩ := by simp only [observe,pos]
  have loc : t1.rip = plus p.entry 161 := by
    change u.rip+5 = _
    rw [pos];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u (Wait.successPlan p .windowsX86) t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 156 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pos h.live ?_) ev
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable loc
  apply (run.append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read x = _
  rw [mem]
  exact h.broad x (fun hit => away (.inl (.inl hit)))

end Quic.ShellTime.X86_64.WaitProof
