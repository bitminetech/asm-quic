import Proofs.QuicShellInitRISCV64Branch
import Expected.QuicShellInitRISCV64Baseline
import Proofs.QuicShellInitContract

noncomputable section
namespace Quic.ShellInit.RISCV64

open Quic.ShellSockaddr (Address TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.ShellSockaddr.RISCV64 (read)
open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private theorem observedPC {base s e} (h : observeAt base s = some e) :
    s.regs.get? .PC = some e.1 := by
  cases hp : s.regs.get? .PC with
  | none => simp [observeAt,hp] at h
  | some pc =>
    simp [observeAt,hp] at h
    repeat' first | split at h
    all_goals
      first
      | cases h; rfl
      | cases h1 : s.regs.get? .x2 <;> simp [h1] at h <;> cases h <;> rfl
      | cases h1 : s.regs.get? .x10 <;> simp [h1] at h <;> cases h <;> rfl
      | cases h1 : s.regs.get? .x11 <;> simp [h1] at h <;> cases h <;> rfl

private theorem deterministic {base target : Address} {s t u : RAMMachine} {es fs}
    (left : Fetched base s es t) (right : Fetched base s fs u)
    (lp : t.regs.get? .PC = some target) (rp : u.regs.get? .PC = some target)
    (li : ∀ e ∈ es, e.1 ≠ target) (ri : ∀ e ∈ fs, e.1 ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next obs _ _ =>
      exact False.elim (ri _ (by simp) (Option.some.inj ((observedPC obs).symm.trans lp)))
  | next obs step tail ih =>
    cases right with
    | done => exact False.elim (li _ (by simp) (Option.some.inj ((observedPC obs).symm.trans rp)))
    | next obs' step' tail' =>
      cases obs.symm.trans obs'
      cases step.symm.trans step'
      obtain ⟨eq,h⟩ := ih tail' lp rp (fun e h => li e (List.mem_cons_of_mem _ h))
        (fun e h => ri e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (List.cons _) eq,h⟩


private theorem planSafe (short : Bool) :
    PlanSafe .linuxRV short bytes.length (plan short) := by
  cases short <;> unfold PlanSafe <;> decide +kernel

def expectedTrace (c : Context) (short : Bool) :=
  preTrace c ++ (setupTrace c ++ (branchTrace c short ++ postTrace c))

private theorem concrete (l : Load .linuxRV) (s : Invocation) :
    registered.Trace (key l s) = expectedTrace s.ctx (decide (s.extent < required)) := by
  change (plan (decide (s.extent < required))).map (Site.event .linuxRV (key l s)) = _
  cases h : decide (s.extent < required) <;> rfl

private theorem verified {c : Context} {n : Nat} (e : Entry c n) :
    ∃ t, Fetched c.base c.entry (expectedTrace c (decide (n < required))) t ∧
      t.regs.get? .x10 = some (result n) ∧ Written n (c.physicalCount - 8) (read t) ∧
      Frame n (c.physicalCount - 8) c.physicalStack 112 (read c.entry) (read t) ∧
      NormalReturn c t := by
  obtain ⟨s1,t1,f1,hx⟩ := prologue e
  obtain ⟨s2,t2,f2,size,limit,p,rc⟩ := setup e f1 hx
  obtain ⟨s3,t3,f3,h⟩ := branch e f2 size limit p rc
  obtain ⟨t,t4,f4,h',normal⟩ := epilogue e f3
  refine ⟨t,t1.append (t2.append (t3.append t4)),h'.trans h,?_,?_,normal⟩
  · intro ok i
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [BitVec.sub_add_cancel,f4.count rfl ok _ i.isLt]
    simp
  · intro p away out
    unfold Count at out
    rw [BitVec.sub_add_cancel] at out
    exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (f4.frame p away out)

theorem equal : Quic.Baseline.Equal registered.Requirements := by
  apply Model.sound
  · intro l s h
    exact ⟨h.placement,h.entry.geometry,h.entry.space⟩
  · exact planSafe
  · intro l s h
    obtain ⟨t, run, status, written, preserved, normal⟩ := verified h.entry
    refine ⟨t, ?_, normal.1, status, written, preserved, normal⟩
    change registered.fetched l s (registered.Trace (key l s)) t
    rw [concrete]
    exact run
  · intro l s es fs t u left right
    exact deterministic left.1 right.1 left.2.1 right.2.1
      left.2.2 right.2.2

theorem linux_equal : LinuxExpected := equal

#print axioms linux_equal

end Quic.ShellInit.RISCV64
