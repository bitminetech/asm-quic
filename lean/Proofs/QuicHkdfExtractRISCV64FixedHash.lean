import Proofs.QuicHkdfExtractRISCV64Guard
import Proofs.AsmCrypto.RISCV64.ABI
namespace Quic.HkdfExtract.RISCV64.ABI
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Quic.TlsHash.RISCV64.Native (Scope)
local notation "Hop" => Crypto.HMACSHA256.RISCV64.Op

set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

variable {q : Scope} {base : Addr} {s t : CPU} {xs : List (List Access)} {r : Reg}



-- Reuse the instruction partition of AsmCrypto.RISCV64.ABI for the fetch trace.
private def noWriteTo (regs : List Reg) (code : List Instruction) : Bool :=
  code.all fun i => regs.all fun r => i.op.destination != some r

private theorem noWrite_append {regs : List Reg} {a b : List Instruction}
    (left : noWriteTo regs a = true) (right : noWriteTo regs b = true) : noWriteTo regs (a ++ b) = true := by
  simp only [noWriteTo, List.all_append, Bool.and_eq_true] at left right ⊢
  exact ⟨left, right⟩

private theorem noWrite_repeat (regs : List Reg) (loop : Nat → List Instruction) (cycle : List Instruction)
    (zero : loop 0 = []) (succ : ∀ n, loop (n+1) = loop n ++ cycle)
    (one : noWriteTo regs cycle = true) (n : Nat) : noWriteTo regs (loop n) = true := by
  induction n with
  | zero => simp [noWriteTo, zero]
  | succ n ih => rw [succ]; exact noWrite_append ih one

private theorem untouched_block : noWriteTo untouchedABIRegs blockCode = true := by
  have loads := noWrite_repeat untouchedABIRegs loadCode loadCycle rfl (fun _ => rfl) (by decide) 16
  have expansion := noWrite_repeat untouchedABIRegs expansionCode expansionCycle rfl (fun _ => rfl) (by decide) 48
  have rounds := noWrite_repeat untouchedABIRegs roundCode roundCycle rfl (fun _ => rfl) (by decide) 64
  simp only [blockCode, List.append_assoc, noWriteTo, List.all_append, Bool.and_eq_true] at ⊢
  exact ⟨by decide, loads, expansion, by decide, rounds, by decide, by decide⟩

private theorem untouched_marker (rem : Nat) : noWriteTo untouchedABIRegs (markerCode rem) = true := by
  by_cases small : rem < 56
  · simpa only [markerCode, if_pos small, if_pos (show 0 < 56 by decide)] using
      (show noWriteTo untouchedABIRegs (markerCode 0) = true by decide)
  · simpa only [markerCode, if_neg small, if_neg (show ¬56 < 56 by decide)] using
      (show noWriteTo untouchedABIRegs (markerCode 56) = true by decide)

attribute [local irreducible] loadCode expansionCode roundCode blockLoop

set_option maxRecDepth 12000 in
private theorem untouched_call (size : Nat) : noWriteTo untouchedABIRegs (callCode size) = true := by
  have blocks (n : Nat) : noWriteTo untouchedABIRegs (blockLoop n) = true := by
    induction n with
    | zero => simp [blockLoop, noWriteTo]
    | succ n ih => rw [blockLoop]; exact noWrite_append ih untouched_block
  have tail : noWriteTo untouchedABIRegs (tailCode (size % 64)) = true :=
    noWrite_append (noWrite_repeat untouchedABIRegs tailPrefix tailCycle rfl (fun _ => rfl)
      (by decide) _) (show noWriteTo untouchedABIRegs (tailCode 0) = true by decide)
  simp only [callCode, callBeforeReturn, List.append_assoc, noWriteTo, List.all_append, Bool.and_eq_true]
  exact ⟨by decide, by decide, by decide, by decide, tail, untouched_marker _, by decide, by decide,
    blocks _, by decide, by decide, by decide, blocks _, by decide, by decide, by decide, by decide⟩


theorem clearLocal {d : Addr} (fit : (d - BitVec.ofInt 64 sha256Offset).toNat ≤ codeEnd) :
    localBodies.all (fun b => localOK d b r) = true := by
  have bounds : ∀ b ∈ localBodies, (BitVec.ofInt 64 b.offset).toNat + b.image.size ≤ 1210 := by
    simp only [localBodies,List.mem_cons,List.not_mem_nil,or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  apply List.all_eq_true.mpr
  intro b mem
  have lo := bounds b mem
  change (d - 18446744073709550272#64).toNat ≤ 1046 at fit
  rw [BitVec.toNat_sub] at fit
  have high : 18446744073709550272 ≤ d.toNat := by
    change (2^64 - 18446744073709550272 + d.toNat) % 2^64 ≤ 1046 at fit
    omega
  have no : ¬ (d - BitVec.ofInt 64 b.offset).toNat < b.image.size := by
    rw [BitVec.toNat_sub_of_le (by change (BitVec.ofInt 64 b.offset).toNat ≤ d.toNat; omega)]
    omega
  simp only [localOK,if_neg no]

theorem hashTrace {code : List Instruction} (exec : ImageExecution (shaAddress base) s code t)
    (clear : ∀ i ∈ code, i.op.destination ≠ some r) : Good base r (shaInstructionEvents code s) := by
  induction exec with
  | nil => rfl
  | @cons s out i tail decoded _ rest ih =>
    rw [Good,shaInstructionEvents,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih (fun j hj => clear j (List.mem_cons_of_mem _ hj))⟩
    change guardAt (s.pc-base) r = true
    have le := (Crypto.RISCV64.decodeAt_range decoded).2
    have fit : (s.pc-shaAddress base).toNat ≤ codeEnd := by omega
    rw [shaAddress,relative] at decoded fit
    rw [guardAt,Bool.and_eq_true]
    refine ⟨clearLocal fit,?_⟩
    simp only [if_pos fit,decoded,bne_iff_ne]
    exact clear i (List.mem_cons_self ..)

theorem hashGood {message : Crypto.Reference.ByteList} {extent : Nat}
    (caller : CallerEntry (shaAddress base) s message extent) (hr : r ∈ untouchedABIRegs) :
    Good base r (shaInstructionEvents (callCode message.bytes.size) s) := by
  obtain ⟨inputs,_⟩ := caller.decoded_layout
  obtain ⟨out,constructed,_⟩ := serial_sha256 (shaAddress base) s message.bytes inputs caller.output_outside
  apply hashTrace constructed.decoded
  intro inst member
  have stable := List.all_eq_true.mp (untouched_call message.bytes.size) inst member
  simpa using List.all_eq_true.mp stable r hr

end Quic.HkdfExtract.RISCV64.ABI
