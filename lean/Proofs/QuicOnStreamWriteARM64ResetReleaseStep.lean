import Proofs.QuicOnStreamWriteARM64ResetStores

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


namespace Cleanup

set_option maxHeartbeats 420000
set_option linter.unusedSimpArgs false


private def writes : List Nat := [16,33,35,39,40,46,48,50,52,56,57]

theorem release_preserved (base : Address) (i : Fin Quic.HeapFree.ARM64.words.length)
    (safe : Stores a (Quic.HeapFree.ARM64.observe base i.val s)) :
    Preserved a s ((Quic.HeapFree.ARM64.program base).evalInst (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) s) := by
  by_cases pos : i.val ∈ writes
  · obtain ⟨i,hi⟩ := i
    simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at pos
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := pos
    · apply single .X64 (.gpr 0x10#5) (.Offset (.gpr 0x00#5) 0x00000000000003c0#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 0x01#5) (.Offset (.gpr 0x03#5) 0x0000000000000008#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 0x01#5) (.RegOffset (.gpr 0x0d#5) (.gpr 0x09#5) .UXTX 3) (by first | exact .inl rfl | exact .inr rfl)
      simp [evalAddrMode,BitVec.sub_eq_add_neg,State.readReg64,extendVal]
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 0x02#5) (.Offset (.gpr 0x03#5) 0x0000000000000010#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .W32 .xzr (.Offset (.gpr 0x10#5) 0x0000000000000004#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .W32 (.gpr 0x09#5) (.Offset (.gpr 0x0e#5) 0x0000000000000000#64) (by first | exact .inl rfl | exact .inr rfl)
      simp [evalAddrMode,BitVec.sub_eq_add_neg,State.readReg64,extendVal]
      exact safe _ _ List.mem_cons_self
    · apply single .W32 (.gpr 0x11#5) (.Offset (.gpr 0x0e#5) 0x0000000000000004#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 0x11#5) (.Offset (.gpr 0x0e#5) 0x0000000000000008#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 0x01#5) (.Offset (.gpr 0x0e#5) 0x0000000000000010#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 0x0c#5) (.Offset (.gpr 0x01#5) 0x0000000000000010#64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 0x0c#5) (.RegOffset (.gpr 0x0d#5) (.gpr 0x09#5) .UXTX 3) (by first | exact .inl rfl | exact .inr rfl)
      simp [evalAddrMode,BitVec.sub_eq_add_neg,State.readReg64,extendVal]
      exact safe _ _ List.mem_cons_self
  · have checked : (List.range 60).all (fun j => writes.contains j ||
        passive Quic.HeapFree.ARM64.instructions[j]!) = true := by decide +kernel
    have bound : i.val < 60 := i.isLt
    have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
    have no : writes.contains i.val = false := by simpa using pos
    apply passive_kept
    simpa only [no,Bool.false_or,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < Quic.HeapFree.ARM64.instructions.length from i.isLt),
      Option.getD_some] using hit

end Cleanup

end Quic.OnStreamWrite.ARM64
