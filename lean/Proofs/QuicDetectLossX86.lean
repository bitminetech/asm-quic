import Expected.QuicDetectLossX86
import Proofs.QuicRecordGoneX86
import Proofs.QuicDetectLossX86Disclosure
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)

open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : Cpu}

theorem certified (os : OS) : InBounds (registered os) := by
  intro l a z t e run
  obtain ⟨log,done⟩ := arbitrary e run
  have ready : Ready l a z := e
  exact ⟨ready.loaded.geometry,log,done.path,done.limit⟩

theorem protected_mem (os : OS) : Protected (registered os) := by
  intro l a z t e run v away
  obtain ⟨log,done⟩ := arbitrary e run
  have no : ¬ mutable os.profile (buffers a) v := fun w => w.elim away.1 away.2
  change bytes t.mem v.toNat = bytes a.initial.mem v.toNat
  rw [bytes_address,bytes_address,done.abi.writes _ no]

theorem request_preserved (os : OS) : Preserved (registered os) := by
  intro l a z t e run i fit
  have h : Ready l a z := e
  let p := buffers a
  have g := h.loaded.geometry
  let v := p.request + BitVec.ofNat 64 i
  have eq : v.toNat = p.request.toNat + i :=
    offset_nat g.inputValid (show i+1 ≤ 16 from fit) (by decide : 0 < 1)
  have atInput : p.input.Contains v := by
    change p.request.toNat ≤ v.toNat ∧ v.toNat < p.request.toNat + 16
    omega
  have no := g.protect_input atInput
  have same := protected_mem os l a z t e run v
    ⟨fun hit => no (.inl hit),fun hit => no (.inr hit)⟩
  rw [eq] at same
  exact same

theorem observe_same (os : OS) {α : Type} (cost : History → α) :
    Observation (registered os) cost := by
  intro l a z t l' b z' u e x e' y same
  obtain ⟨i,left⟩ := arbitrary e x
  obtain ⟨j,right⟩ := arbitrary e' y
  have ra : Ready l a z := e
  have rb : Ready l' b z' := e'
  exact ⟨i,j,left.path,right.path,congrArg cost (Completed.sameTrace same ra.loaded rb.loaded left right)⟩

theorem implements (os : OS) : Equal (Registered.requirements (registered os)) := by
  let m := registered os
  have ref : Results m := by
    intro l a z t e run
    obtain ⟨_,done⟩ := arbitrary e run
    exact done.result
  have status : Every m (fun _ a _ t => m.status t = some (Registered.status (m.input a).x)) := by
    intro l a z t e run
    obtain ⟨_,done⟩ := arbitrary e run
    exact congrArg some done.abi.result
  have rollback : Rollback m := by
    intro l a z t e run fail
    have res := status l a z t e run
    have bad : ¬ (m.input a).x.space ≤ 2 := by
      intro valid
      apply fail
      rw [res,Registered.status,if_pos valid]
    have effect := ref l a z t e run
    dsimp only at effect
    unfold Effect at effect
    rw [if_neg bad] at effect
    exact effect
  have progress : Terminates m := by
    intro l a z e
    have e : Ready l a z := e
    obtain ⟨_,t,done⟩ := total e
    exact ⟨t,done.path.raw e.loaded done.abi,fun _ => done.path.unique e.loaded done.abi⟩
  have abi : Every m (fun _ a _ t => m.abi a t) := by
    intro l a z t e run
    obtain ⟨_,done⟩ := arbitrary e run
    have ret := done.abi
    exact ⟨ret.pc,ret.sp,ret.live,ret.other,ret.regs⟩
  have calls : m.callees := by
    refine ⟨space_equal os,record_equal os,RecordGone.X86_64.implements os,?_,?_⟩
    · cases os with
      | linux => exact CCLost.X86_64.linux_equal
      | macos => exact CCLost.X86_64.macos_equal
      | windows => exact CCLost.X86_64.windows_equal
    · cases os with
      | linux => exact PersistentCongestion.Baseline.linux_x86_equal
      | macos => exact PersistentCongestion.Baseline.macos_x86_equal
      | windows => exact PersistentCongestion.Baseline.windows_x86_equal
  have acc := certified os
  have protect := protected_mem os
  have trace := observe_same os id
  have timing := @observe_same os Nat
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨status,ref,ref,⟨request_preserved os,ref⟩,rollback,ref,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,ref,acc,⟨calls,acc⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨rollback,acc⟩,acc,acc⟩

theorem linux_equal : LinuxExpected := implements .linux
theorem windows_equal : WindowsExpected := implements .windows
theorem macos_equal : MacosExpected := implements .macos

end Quic.DetectLoss.Machine.X86_64
