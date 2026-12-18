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


private def writes : List Nat := [0,5,16]

theorem reset_preserved (base : Address) (i : Fin Quic.StreamResetLocal.ARM64.words.length)
    (safe : Stores a (Quic.StreamResetLocal.ARM64.observe base i.val s)) :
    Preserved a s ((Quic.StreamResetLocal.ARM64.program base).evalInst (Quic.StreamResetLocal.ARM64.instructions[i.val]'(by exact i.isLt)) s) := by
  by_cases pos : i.val ∈ writes
  · obtain ⟨i,hi⟩ := i
    simp only [writes,List.mem_cons,List.not_mem_nil,or_false] at pos
    obtain rfl | rfl | rfl := pos
    · apply double (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))
      have ok := safe (s.sp - 16) 16 List.mem_cons_self
      simpa [evalAddrMode,State.readReg64,BitVec.sub_eq_add_neg] using ok
    · apply single .X64 (.gpr 4) (.Offset (.gpr 3) 64) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
    · apply single .X64 (.gpr 9) (.Offset (.gpr 3) 48) (by first | exact .inl rfl | exact .inr rfl)
      exact safe _ _ List.mem_cons_self
  · have checked : (List.range 21).all (fun j => writes.contains j ||
        passive Quic.StreamResetLocal.ARM64.instructions[j]!) = true := by decide +kernel
    have bound : i.val < 21 := i.isLt
    have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
    have no : writes.contains i.val = false := by simpa using pos
    apply passive_kept
    simpa only [no,Bool.false_or,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < Quic.StreamResetLocal.ARM64.instructions.length from i.isLt),
      Option.getD_some] using hit

end Cleanup

end Quic.OnStreamWrite.ARM64
