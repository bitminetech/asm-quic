import Proofs.QuicShellAddressX86_64
import Expected.QuicShellAddressX86_64Baseline
import Proofs.QuicShellAddressContract

namespace Quic.ShellAddress.X86_64

open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult
open X86

open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private theorem deterministic {os base} {target : Address} {s t u : Cpu} {es fs}
    (left : Fetched os base s es t) (right : Fetched os base s fs u)
    (lp : t.rip = target) (rp : u.rip = target)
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
    PlanSafe (profile os) f (bytes os).length (plan os f) := by
  cases os <;> cases f <;> unfold PlanSafe <;> decide +kernel

private theorem concrete (os : OS) (l : Load (profile os)) (s : Invocation) :
    (registered os).Trace (key os l s) = expectedTrace os l.actualEntry s.family (buffers s.cpu) s.cpu.regs.rsp := by
  rcases s with ⟨s, f⟩
  cases os <;> cases f <;> first | rfl | simp only [expectedTrace, familyOffset,
    show (buffers s).input + BitVec.ofNat 64 0 = (buffers s).input from BitVec.add_zero _] <;> rfl

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply Model.sound
  · intro l s h
    refine ⟨h.placement, ?_⟩
    exact h.entry.extents
  · exact planSafe os
  · intro l s h
    obtain ⟨t, run, result, normal⟩ := verified os l.actualEntry s.family s.cpu h.entry
    have success : (registered os).result t = some status := by
      exact congrArg some (congrArg X86.Regs.rax normal.2.1)
    refine ⟨t, ?_, congrArg some normal.1, success, result.1, ?_, normal⟩
    · change (registered os).fetched l s ((registered os).Trace (key os l s)) t
      rw [concrete]
      exact run
    · exact result.2
  · intro l s es fs t u left right
    exact deterministic left.1 right.1 (Option.some.inj left.2.1) (Option.some.inj right.2.1)
      left.2.2 right.2.2

theorem completed {os : OS} {l : Load (profile os)} {v : Invocation} {es} {t : Cpu}
    (h : Admitted os l v) (run : (registered os).Complete l v es t) :
    NormalReturn v.cpu t ∧ ByteResult v.family (buffers v.cpu) v.cpu.mem.read t.mem.read := by
  have out : (registered os).Output := (equal os).referenceOutput
  exact ⟨(equal os).callingConvention.2 l v es t h run,out l v es t h run⟩

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

#print axioms linux_equal

end Quic.ShellAddress.X86_64
