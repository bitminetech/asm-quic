import Proofs.QuicShellWaitX86Native



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def FirstMac (p : Key) (s : Cpu) (w : Resources) (sample : Monotonic .macos) (t : Cpu) :=
  Armed .macos p s w t ∧ t.rip = plus p.entry 35 ∧
    sample = .macos (t.regs.rax)

theorem monoMac {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) (sample : Monotonic .macos) :
    Wait.Block (model .macos) p s ⟨.monotonic,sample.answer⟩
      (Wait.beginPlan p .macosX86 ++ Wait.monoPlan p .macosX86 ++ Wait.monoTestPlan p .macosX86)
      (fun t => if sample.read.isSome then FirstMac p s w sample t
        else Stable .macos p s t ∧ t.rip = plus p.entry 143) := by
  intro cs ys post resume
  obtain ⟨u,init,h,initPC⟩ := arm_macos e input
  have pc0 : u.rip = plus p.entry 20 := initPC
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩ = ⟨plus p.entry 20,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opbf06000000 u
  have next0 : t1.rip = plus p.entry 25 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have setup : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 20 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 20 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf06000000_eq u h.live]
    exact .nil _
  have active : Armed .macos p s w t1 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩
  have allowed : Permitted .macos p t1 .first := by
    intro d hd
    change d ∈ [Region.mk 0 0,Region.mk 0 0] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hd
    subst d
    exact ⟨by change 0+0 ≤ 2^64; decide,fun x h => False.elim (Nat.not_lt_zero _ h.2)⟩
  obtain ⟨t,call,xfer⟩ := transfer_macos_0 e active next0 .monotonic rfl
    (fun _ _ => ⟨rfl,rfl⟩) allowed
  have within : ∀ x, Wait.touched .macosX86 .first (args .macos t) x → transient .macos p x := by
    intro x hit
    rcases hit with h | h <;> exact False.elim (Nat.not_lt_zero _ h.2)
  refine (init.append (setup.append call)).thenRun (ys := .native none .first .monotonic ::
    (Wait.monoTestPlan p .macosX86 ++ ys)) ?_
  cases sample with
  | macos n =>
    refine .invoke xfer.early xfer.gate xfer.call.ready (wordPossible t .first n) ?_
    intro z r
    change Reply .macos p t .first (.word n) z at r
    obtain ⟨act,loc⟩ := xfer.call.after e.geometry r within
    have result : z.regs.rax = n := r.result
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

end Quic.ShellTime.X86_64.WaitProof
