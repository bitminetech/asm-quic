import Proofs.QuicShellWaitARM64Native



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def FirstMac (p : Key) (s : State) (w : Resources) (sample : Monotonic .macos) (t : State) :=
  Armed .macos p s w t ∧ t.pc = plus p.entry 48 ∧
    sample = .macos (reg t 0)

theorem monoMac {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) (sample : Monotonic .macos) :
    Wait.Block (model .macos) p s ⟨.monotonic,sample.answer⟩
      (Wait.beginPlan p .macosArm ++ Wait.monoPlan p .macosArm ++ Wait.monoTestPlan p .macosArm)
      (fun t => if sample.read.isSome then FirstMac p s w sample t
        else Stable .macos p s t ∧ t.pc = plus p.entry 160) := by
  intro cs ys post resume
  obtain ⟨u,init,h,initPC⟩ := arm_macos e input
  have pc0 : u.pc = plus p.entry 36 := initPC
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 0) 6 0) = ⟨plus p.entry 36,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op528000c0 u
  have next0 : t1.pc = plus p.entry 40 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have setup : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 36 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨9,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 0) 6 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op528000c0_eq _ u]
    exact .nil _
  have active : Armed .macos p s w t1 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩
  have allowed : Permitted .macos p t1 .first := by
    intro d hd
    change d ∈ [Region.mk 0 0,Region.mk 0 0] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hd
    subst d
    intro bad;contradiction
  obtain ⟨t,call,xfer⟩ := transfer_macos_0 e active next0 .monotonic rfl
    (⟨rfl,rfl⟩) allowed
  have within : ∀ x, Wait.touched .macosArm .first (args t) x → transient .macos p x := by
    intro x hit
    rcases hit with h | h <;> exact False.elim (Nat.not_lt_zero _ h.2)
  refine (init.append (setup.append call)).thenRun (ys := .native none .first .monotonic ::
    (Wait.monoTestPlan p .macosArm ++ ys)) ?_
  cases sample with
  | macos n =>
    refine .invoke xfer.early xfer.gate xfer.call.ready (wordPossible t .first n) ?_
    intro z r
    change Reply .macos p t .first (.word n) z at r
    obtain ⟨act,loc⟩ := xfer.call.after e.geometry r within
    have result : reg z 0 = n := r.result
    by_cases zero : n = 0
    · obtain ⟨v,check,hv,pos,_,_⟩ := take_macos e act loc (result.trans zero)
      apply check.thenRun
      apply resume v
      rw [Monotonic.read,if_pos zero]
      exact ⟨hv.toStable,pos⟩
    · obtain ⟨v,check,hv,pos,_,value⟩ := skip_macos e act loc (fun hz => zero (result.symm.trans hz))
      apply check.thenRun
      apply resume v
      rw [Monotonic.read,if_neg zero]
      exact ⟨hv,pos,congrArg Monotonic.macos (value.trans result).symm⟩

end Quic.ShellTime.ARM64.WaitProof
