import Proofs.QuicCrxCompactRISCV64Decision

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def guardTail (l : Load .linuxRV) (s : Guest) : Option Word → List Observation
  | none => exitTrace l 300
  | some last => (decision l s last).1.map (plain l.actualEntry) ++ exitTrace l (decision l s last).2

def unchangedTrace (l : Load .linuxRV) (s : Guest) :=
  validationTrace l s ++ guardTail l s (checkedEnd l s)

def Terminal (l : Load .linuxRV) (s : Guest) (trace : List Observation) :=
  ∃ t, Chain (machine.step l) s trace t ∧ machine.complete l t ∧
    (machine.status t, machine.byte t) = result machine l s ∧ machine.abi l s t

theorem finishUnchanged (entry : Entered machine l s) (c : Cursor l s pc)
    (initial : Initial c) (run : Executes l s trace s.machine c.cpu)
    (exit : pc = 300 ∨ pc = 292 ∨ pc = 308)
    (output : result machine l s = (exitCode pc, liveByte s s.machine)) :
    Terminal l s (trace ++ exitTrace l pc) := by
  obtain ⟨t,finish,done,abi,statusEq,mem⟩ := runExit entry pc c exit
  have original := mem.trans initial.unchanged
  have start : withMachine s s.machine = s := by cases s; rfl
  have all := chainAppend run finish
  rw [start] at all
  refine ⟨withMachine s t,all,done,?_,abi⟩
  rw [output]
  exact Prod.ext statusEq (by funext a; simp [machine,withMachine,liveByte,original])

theorem unchangedRun (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) (skip : ¬willMove l s) :
    Terminal l s (unchangedTrace l s) ∧ (unchangedTrace l s).length ≤ 49 ∧
    ∀ o ∈ unchangedTrace l s, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  have checked := validate entry small pos
  have before := validationLength l s small
  unfold unchangedTrace
  cases hit : checkedEnd l s with
  | none =>
    rw [hit] at checked
    obtain ⟨c,run,init⟩ := checked
    rw [guardTail]
    refine ⟨finishUnchanged entry c init run (.inl rfl) (rejectedResult small pos hit), ?_, ?_⟩
    · rw [List.length_append]
      change _ + 2 ≤ 49
      omega
    · intro o mem
      rcases List.mem_append.mp mem with h | h
      · exact validationSafe entry small pos o h
      · exact exitSafe entry 300 (.inl rfl) o h
  | some last =>
    rw [hit] at checked
    obtain ⟨c,run,init⟩ := checked
    obtain ⟨d,guarded,post⟩ := checkBounds entry c init
    obtain ⟨_,exit,code⟩ := (decisionOutcome small pos hit).resolve_left (fun x => skip x.1)
    have output := unchangedOutput skip
    rw [← code] at output
    rw [guardTail, ← List.append_assoc]
    refine ⟨finishUnchanged entry d post.toInitial (chainAppend run guarded) exit output,?_,?_⟩
    · have mid : (decision l s last).1.length ≤ 9 :=
        (boundsSites (baseWord l s) last (takenWord l s)).1
      simp only [List.length_append,List.length_map,exitTrace,List.length_cons,List.length_nil]
      omega
    · intro o mem
      simp only [List.mem_append] at mem
      rcases mem with (h|h)|h
      · exact validationSafe entry small pos o h
      · exact boundsSafe entry (baseWord l s) last (takenWord l s) o h
      · exact exitSafe entry _ exit o h

theorem unchangedAll (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) (skip : ¬willMove l s)
    (run : Chain (machine.step l) s trace t) :
    (∀ o ∈ trace, Safe .linuxRV machine.image (machine.byte s) (key l s) o) ∧
    trace.length ≤ 49 ∧
    (machine.complete l t → trace = unchangedTrace l s ∧
      (machine.status t, machine.byte t) = result machine l s ∧ machine.abi l s t) := by
  obtain ⟨⟨out,execution,done,resultEq,abi⟩,bound,safe⟩ := unchangedRun entry small pos skip
  have halt := stopped done
  obtain ⟨tail, whole, _⟩ := chainPrefix (step := step (resume l)) (deterministic (resume l)) run execution halt
  refine ⟨fun o mem => safe o ?_, ?_, ?_⟩
  · rw [whole]
    exact List.mem_append_left _ mem
  · rw [whole, List.length_append] at bound
    omega
  · intro terminal
    obtain ⟨traceEq, stateEq⟩ :=
      completedUnique (step := step (resume l)) (deterministic (resume l)) run execution (stopped terminal) halt
    subst t
    exact ⟨traceEq, resultEq, abi⟩

end Quic.CrxCompact.RISCV64
