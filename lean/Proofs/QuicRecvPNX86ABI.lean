import Proofs.QuicRecvPNX86Refines

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private def ambient (s : Cpu) : Cpu :=
  {s with regs := default, rip := 0, flags := default, mem := default, oracle := default, ms := none}

private def Quiet (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s

private theorem quietHalt (s : Cpu) (e : MsErr) : Quiet s (s.halt e) := by
  unfold Cpu.halt
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem quietRipChecked (s : Cpu) (a : Val) : Quiet s (s.setRipChecked a) := by
  unfold Cpu.setRipChecked
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact quietHalt s _

set_option hygiene false in
local macro "quiet_scalar" : tactic => `(tactic| (
  simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
    Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked, if_true]
  first
  | exact ⟨rfl, rfl, rfl⟩
  | exact quietRipChecked _ _
  | (split <;> first | exact ⟨rfl, rfl, rfl⟩ | exact quietRipChecked _ _ | exact quietHalt _ _)
  | (simp [Quiet, ambient, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Oracle.draw,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRipChecked, Cpu.halt, Cpu.push, Cpu.popValue,
      Flags.add, Flags.sub, Flags.inc, Flags.dec, Flags.logic, Flags.fromResult]
     repeat' split
     all_goals simp_all [Quiet, ambient, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Oracle.draw,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRipChecked, Cpu.halt, Cpu.push, Cpu.popValue,
      Flags.add, Flags.sub, Flags.inc, Flags.dec, Flags.logic, Flags.fromResult])))

private def quietForm : Op → Bool
  | .push .q (.reg _) | .pop .q (.reg _) | .ret | .call (.rel _) | .jmp (.rel _) | .jcc _ _ => true
  | .mov .q (.reg _) (.reg _) | .mov .q (.reg _) (.mem _) | .mov .q (.mem _) (.reg _)
  | .mov .q (.mem _) (.imm _) | .mov .d (.reg _) (.imm _) | .lea .q _ _ => true
  | .bin .cmp .q (.reg _) (.reg _) | .bin .cmp .q (.reg _) (.imm _)
  | .bin .cmp .q (.reg _) (.mem _)
  | .bin .add .q (.reg _) (.reg _) | .bin .add .q (.reg _) (.imm _)
  | .bin .add .q (.reg _) (.mem _) | .bin .sub .q (.reg _) (.imm _)
  | .bin .xor .d (.reg _) (.reg _) => true
  | .un .inc .q (.reg _) | .un .inc .q (.mem _) | .un .dec .q (.reg _)
  | .shift .shl .q (.reg _) (.imm8 4) => true
  | _ => false

private theorem scalarQuiet (op : Op) (n : Nat) (s : Cpu) (live : s.ms = none)
    (form : quietForm op = true) : Quiet s (step ⟨op,n⟩ s) := by
  unfold quietForm at form
  split at form
  all_goals try contradiction
  all_goals quiet_scalar

private theorem receiverForm {base : Address} {s : Cpu} {i : Instr}
    (found : fetchReceiver base s = some i) : quietForm i.op = true := by
  unfold fetchReceiver at found
  split at found
  · simp at found
  · rename_i off bs inst row
    split at found
    · cases found
      have member := List.mem_of_find?_eq_some row
      have check : ∀ r ∈ receiverEncodings, quietForm r.2.2.op = true := by decide +kernel
      exact check _ member
    · simp at found

private theorem insertForm (bs : List UInt8) {i : Instr} :
    Quic.RangeInsert.X86_64.decode bs = some i → quietForm i.op = true := by
  rw [Quic.RangeInsert.X86_64.decode.eq_def]
  split <;> intro h <;> cases h <;> decide

private theorem removeForm (bs : List UInt8) {i : Instr} :
    Quic.RangeRemove.X86_64.decode bs = some i → quietForm i.op = true := by
  rw [Quic.RangeRemove.X86_64.decode.eq_def]
  split <;> intro h <;> cases h <;> decide


private theorem leafForm (base : Address) (code : Linked.Code) (decode : List UInt8 → Option Instr)
    (forms : ∀ bs {i}, decode bs = some i → quietForm i.op = true)
    {s : Cpu} {i : Instr} (found : fetchLeafAt base code decode s = some i) :
    quietForm i.op = true := by
  unfold fetchLeafAt at found
  dsimp only at found
  split at found
  · simp at found
  · exact forms _ found

private theorem fetchForm {os : OS} {l : Load os.profile} {s : Cpu} {i : Instr}
    (found : fetch l s = some i) : quietForm i.op = true := by
  unfold fetch at found
  cases wrapper : fetchReceiver l.actualEntry s with
  | some inst =>
    rw [wrapper] at found
    cases found
    exact receiverForm wrapper
  | none =>
    rw [wrapper] at found
    change Option.orElse (fetchLeafAt (Linked.insertEntry l) (Linked.insertCode os.profile) insertDecode s)
      (fun _ => fetchLeafAt (Linked.removeEntry l) (Linked.removeCode os.profile) removeDecode s) = some i at found
    cases inserted : fetchLeafAt (Linked.insertEntry l) (Linked.insertCode os.profile) insertDecode s with
    | some inst =>
      rw [inserted] at found
      cases found
      exact leafForm _ _ _ insertForm inserted
    | none =>
      rw [inserted] at found
      exact leafForm _ _ _ removeForm found

private theorem quietExecution {os : OS} {l : Load os.profile} {s t : Cpu} {es cs}
    (run : Executes l s es cs t) : Quiet s t := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | @next s t inst es cs live notReturned fetched tail ih =>
    have form := fetchForm fetched
    have head : Quiet s (step inst s) := by
      cases inst
      exact scalarQuiet _ _ _ live form
    exact ⟨ih.1.trans head.1, ih.2.1.trans head.2.1, ih.2.2.trans head.2.2⟩

theorem executionStable {os : OS} {l : Load os.profile} {g t : Guest} {es cs}
    (run : (model os).run l g es cs t) : (model os).stable g t :=
  (quietExecution run.2.2).2.1

theorem executionABI (os : OS) :
    Across (model os) (fun l s _ _ t => (model os).abi l s t) := by
  intro l g es cs t loaded run
  obtain ⟨_, _, _, ran, abi, _, _, _⟩ := executeReceiver loaded
  have final : ReturnABI l g t.machine := (deterministic run.2.2 ran).2.2.symm ▸ abi
  have quiet := quietExecution run.2.2
  refine ⟨final.atCaller, final.live, final.stack, final.saved, quiet.1, ?_⟩
  have frames := congrArg (fun c : Cpu =>
    {c with regs := g.machine.regs, rip := g.machine.rip, flags := g.machine.flags, mem := g.machine.mem, oracle := g.machine.oracle}) quiet.2.2
  generalize gs : g.machine = start at frames loaded final ⊢
  generalize ts : t.machine = finish at frames final ⊢
  have entered : start.ms = none := gs ▸ loaded.running
  have exited : finish.ms = none := final.live
  cases start
  cases finish
  simp_all [ambient]

end Quic.RecvPN.X86_64
