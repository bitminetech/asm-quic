import Proofs.QuicShellSockaddrARM64
import Expected.QuicShellSockaddrARM64Baseline
import Proofs.QuicShellSockaddrContract

namespace Quic.ShellSockaddr.ARM64

open Arm64
open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private theorem deterministic {prog} {target : Address} {s t u : State} {es fs}
    (left : Fetched prog s es t) (right : Fetched prog s fs u)
    (lp : t.pc = target) (rp : u.pc = target)
    (li : ∀ e ∈ es, e.1 ≠ target) (ri : ∀ e ∈ fs, e.1 ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (ri _ List.mem_cons_self lp)
  | next _ f _ ih =>
    cases right with
    | done => exact False.elim (li _ List.mem_cons_self rp)
    | next _ g tail =>
      cases f.symm.trans g
      obtain ⟨eq,h⟩ := ih tail lp rp (fun e h => li e (List.mem_cons_of_mem _ h))
        (fun e h => ri e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (List.cons _) eq,h⟩

private theorem planSafe (os : OS) (f : Family) :
    PlanSafe (profile os) (serialized os).length (plan os f) := by
  cases os <;> cases f <;> unfold PlanSafe <;> decide +kernel

private theorem concrete (os : OS) (l : Load (profile os)) (s : Invocation) :
    (registered os).Trace (key os l s) = expectedTrace os l.actualEntry s.family (buffers s.cpu) := by
  rcases s with ⟨s, f⟩
  cases os <;> cases f <;> rfl

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply Model.sound
  · intro l s h
    refine ⟨h.placement, ?_⟩
    have eq : (serialized os).length = 4 * (words os).length := by cases os <;> rfl
    change EntryBuffers (buffers s.cpu) l.actualEntry (serialized os).length
    rw [eq]
    exact h.entry.extents
  · exact planSafe os
  · intro l s h
    obtain ⟨t, run, result, normal⟩ := verified os l.actualEntry s.family s.cpu h.entry
    have success : (registered os).result t = some status := by
      exact congrArg some normal.2.2.2.1
    refine ⟨t, ?_, congrArg some normal.1, success, ⟨result.1, result.2.1⟩, ?_, normal⟩
    · change (registered os).fetched l s ((registered os).Trace (key os l s)) t
      rw [concrete]
      exact run
    · exact result.2.2
  · intro l s es fs t u left right
    exact deterministic left.1 right.1 (Option.some.inj left.2.1) (Option.some.inj right.2.1)
      left.2.2 right.2.2

theorem completed {os : OS} {l : Load (profile os)} {v : Invocation} {es} {t : State}
    (h : Admitted os l v) (run : (registered os).Complete l v es t) :
    NormalReturn v.cpu t ∧ ByteResult os v.family (buffers v.cpu) v.cpu.mem.read8 t.mem.read8 ∧
    Frame (buffers v.cpu) v.cpu.mem t.mem := by
  have out : (registered os).Output := (equal os).referenceOutput
  obtain ⟨written,frame⟩ := out l v es t h run
  have abi : NormalReturn v.cpu t := (equal os).callingConvention.2 l v es t h run
  have trace : (registered os).Footprint := (equal os).memoryBounds
  have events := (trace l v es t h run).2.2.2.trans (concrete os l v)
  obtain ⟨u,fetched,ret,mem⟩ := verifiedWithFrame h.entry
  have early : ∀ e ∈ expectedTrace os l.actualEntry v.family (buffers v.cpu),
      e.1 ≠ v.cpu.readReg64 .lr := events ▸ run.2.2
  have eq := (deterministic run.1 fetched abi.1 ret.1 run.2.2 early).2
  exact ⟨abi,⟨written.1,written.2,frame⟩,eq.symm ▸ mem⟩

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

#print axioms linux_equal

end Quic.ShellSockaddr.ARM64
