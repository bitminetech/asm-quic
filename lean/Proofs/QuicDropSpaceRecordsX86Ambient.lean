import Proofs.QuicDropSpaceRecordsX86Pre
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Quic.RingTidy.X86_64 (Fetched fetch encoding)

private theorem checkedRip (s : Cpu) (a : Val) : ambient (s.setRipChecked a) = ambient s := by
  unfold Cpu.setRipChecked
  split
  · rfl
  · unfold Cpu.halt;split <;> rfl

private theorem memberFrame (s : Cpu) (running : s.ms = none) (row : List UInt8 × Instr)
    (hit : row ∈ encoding) : ambient (step row.2 s) = ambient s := by
  simp only [encoding,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [step,Cpu.stopped,running,Option.isSome_none,Bool.false_eq_true,if_false,
      Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,if_true]
    first
    | (rw [checkedRip];try rfl)
    | (split <;> first | rw [checkedRip] | rfl)
    | rfl
    | (simp [Quic.RecordAt.X86_64.ambient,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Oracle.draw,
        Cpu.writeOperand,Cpu.writeMem,Cpu.setRipChecked,Cpu.halt,Cpu.popValue,
        Flags.add,Flags.sub,Flags.logic,Flags.fromResult]
       repeat' split
       all_goals repeat' first | rfl | apply And.intro)

theorem tidyAmbient {base : Val} {es : List Access} (run : Fetched base es s t) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | next live decode exec _ ih =>
    refine ih.trans ?_
    rw [← exec]
    unfold fetch Quic.RingTidy.X86_64.decode at decode
    obtain ⟨row,found,rfl⟩ := Option.map_eq_some_iff.mp decode
    exact memberFrame _ live _ (List.mem_of_find?_eq_some found)


end Quic.DropSpaceRecords.X86_64
