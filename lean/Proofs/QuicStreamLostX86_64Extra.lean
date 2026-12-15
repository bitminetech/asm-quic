import Proofs.QuicStreamLostX86_64Kind
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open HeapFree.X86_64 (ambient)
open Quic.CrxTouches.Registered (Chain Obs)

private theorem checkedRip (s : Cpu) (a : Val) : ambient (s.setRipChecked a) = ambient s := by
  unfold Cpu.setRipChecked
  split
  · rfl
  · unfold Cpu.halt;split <;> rfl

open RangesAdd.X86_64 (scalarOp decode_scalar)

private theorem stays (s : Cpu) (ins : Instr) (live : s.ms = none)
    (ok : scalarOp ins.op = true) : ambient (step ins s) = ambient s := by
  obtain ⟨op,len⟩ := ins
  change scalarOp op = true at ok
  unfold scalarOp at ok
  split at ok <;> try contradiction
  all_goals simp only [step,Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,
    Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,if_true]
  all_goals first
    | rfl
    | (rw [checkedRip];try rfl)
    | (repeat' split
       all_goals first | rfl | rw [checkedRip] | (simp [ambient,live,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
          Cpu.undefBit,Oracle.draw,Cpu.writeOperand,Cpu.writeMem,Cpu.setRipChecked,Cpu.halt,Cpu.popValue,
          Flags.add,Flags.sub,Flags.logic,Flags.fromResult];try rfl))

theorem kept {base cont : Address} {es : List Obs}
    (run : Chain (RangesAdd.X86_64.transition base cont) s es t) :
    ambient t = ambient s := by
  induction run with
  | nil => rfl
  | next head _ ih =>
    obtain ⟨_,live,_,ins,fetched,_,rfl⟩ := head
    exact ih.trans (stays _ ins live (decode_scalar fetched))

end Quic.StreamLoss.X86_64
