import Proofs.AsmCrypto.HKDFSHA256.RISCV64SailExtraOffsets
import Proofs.AsmCrypto.RISCV64.Generated.SailHKDFSHA256ExpandDecode
import Proofs.AsmCrypto.RISCV64.Generated.SailHKDFSHA256ExtractDecode
import Proofs.AsmCrypto.HMACSHA256.RISCV64SailResolver

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64 (Op decodeAt decodeAtBound routineAddress acceptedOffsets
  accepted_mem runtime_width packedWidth linked_fetch_bytes LocalDecodeCertificate HMACBody localBodies)
open LeanRV64D LeanRV64D.Functions

private inductive Body : Routine → Prop where
  | extract : Body extract
  | expand : Body expand

private def staticOperands (op : Op) : Bool :=
  match op with
  | .scalar i => validOperands i.op
  | .jal d displacement => d != 0 && displacement.toNat % 2 == 0
  | _ => true

private def metadata (r : Routine) (off : Nat) : Bool :=
  match decodeAt r off with
  | none => false
  | some op => decide (decodeAtBound r off r.image.size = some op ∧
      op.width = packedWidth r off) && (staticOperands op || (r.offset == expand.offset && off == 0x2a))

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def expandedSite (off : Nat) : Bool :=
  (!(decodeAt expand off).isSome) ||
    (metadata expand off && (checkedHKDFSHA256ExpandStarts ++ expandExtraOffsets).contains off)

private theorem chunk0 : (List.range' 0 64).all expandedSite = true := by
  decide +kernel

private theorem chunk1 : (List.range' 64 64).all expandedSite = true := by
  decide +kernel

private theorem chunk2 : (List.range' 128 64).all expandedSite = true := by
  decide +kernel

private theorem chunk3 : (List.range' 192 64).all expandedSite = true := by
  decide +kernel

private theorem chunk4 : (List.range' 256 64).all expandedSite = true := by
  decide +kernel

private theorem chunk5 : (List.range' 320 64).all expandedSite = true := by
  decide +kernel

private theorem chunk6 : (List.range' 384 64).all expandedSite = true := by
  decide +kernel

private theorem chunk7 : (List.range' 448 64).all expandedSite = true := by
  decide +kernel

private theorem expandedChecked (off : Nat) (h : off ∈ acceptedOffsets expand) :
    metadata expand off = true ∧ (checkedHKDFSHA256ExpandStarts ++ expandExtraOffsets).contains off = true := by
  obtain ⟨inside, valid⟩ := List.mem_filter.mp h
  have upper : expand.image.size = 490 := rfl
  have limit := List.mem_range.mp inside
  have member : off ∈ List.range' (off / 64 * 64) 64 := by
    simpa only [List.mem_range'_1] using (show off / 64 * 64 ≤ off ∧ off < off / 64 * 64 + 64 by omega)
  have tested (k : Nat) (bound : k < 8) : (List.range' (k*64) 64).all expandedSite = true := by
    have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
    · exact chunk5
    · exact chunk6
    · exact chunk7
  have ok := List.all_eq_true.mp (tested (off / 64) (by omega)) off member
  simpa only [expandedSite,valid,Bool.not_true,Bool.false_or,Bool.and_eq_true] using ok

private theorem checked {r : Routine} (body : Body r) :
    (acceptedOffsets r).all (metadata r) = true := by
  cases body with
  | extract => decide +kernel
  | expand => exact List.all_eq_true.mpr fun i h => (expandedChecked i h).1

private theorem extractComplete :
    (acceptedOffsets extract).all checkedHKDFSHA256ExtractStarts.contains = true := by decide +kernel

private theorem expandComplete :
    (acceptedOffsets expand).all (checkedHKDFSHA256ExpandStarts ++ expandExtraOffsets).contains = true :=
  List.all_eq_true.mpr fun i h => (expandedChecked i h).2

private theorem atAccepted {r : Routine} {off : Nat} (body : Body r) (m : RegisterMachine)
    (profile : DecodeProfile m) (h : off ∈ acceptedOffsets r) : HMACImageDecodeAt r m off := by
  cases body with
  | extract =>
    exact hkdfsha256extractDecodeAtStarts m profile off (List.contains_iff_mem.mp (List.all_eq_true.mp extractComplete _ h))
  | expand =>
    rcases List.mem_append.mp (List.contains_iff_mem.mp (List.all_eq_true.mp expandComplete _ h)) with start | extra
    · exact hkdfsha256expandDecodeAtStarts m profile off start
    · exact expandExtraDecode m profile off extra

/-- HKDF uses C.LUI for an immediate outside ADDI's range. Sail expands it to
LUI, so this special case never enters the SHA arithmetic projection. -/
private theorem expandedLui {m : RegisterMachine} (profile : DecodeProfile m)
    {bytes : Nat} {ast : instruction}
    (h : decodeResult m (fun idx => expand.image[idx]!.toBitVec) 0x2a expand.image.size =
         some (bytes, .ok ast m)) : shaInstruction (bytes,ast) = none := by
  have runtime : ∃ (n : Nat) (a : instruction) (p : Option Crypto.RISCV64.Instruction),
      decodeResult m (fun idx => expand.image[idx]!.toBitVec) 0x2a expand.image.size = some (n,.ok a m) ∧
      some (shaInstruction (n,a)) = some p ∧ some (none : Option Crypto.RISCV64.Instruction) = some p := by
    sail_decode16 (0x6289#16) in m under profile as (fun x => some (shaInstruction x))
      agrees (some (none : Option Crypto.RISCV64.Instruction))
  obtain ⟨n,a,p,decoded,shared,empty⟩ := runtime
  rw [h] at decoded
  cases Option.some.inj decoded
  exact (Option.some.inj shared).trans (Option.some.inj empty).symm

private theorem localCertificate {r : Routine} (body : Body r) {base : Addr} {config : Machine}
    {s : CPU} {op : Op} (_board : DecodeProfile config)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op) :
    LocalDecodeCertificate base config r s op := by
  obtain ⟨legacy,_,_⟩ := linked_fetch_bytes r base s op fetched
  let off := (s.pc - routineAddress base r).toNat
  have inside : off < r.image.size := by
    apply Classical.byContradiction; intro outside
    unfold Routine.fetch at fetched
    simp only [off] at outside
    simp only [guard, if_neg outside, failure, Bind.bind, Option.bind] at fetched
    contradiction
  have member := accepted_mem inside legacy
  have fields := List.all_eq_true.mp (checked body) off member
  change decodeAt r off = some op at legacy
  simp only [metadata,legacy,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at fields
  have full : staticOperands op = true ∨ r = expand ∧ off = 0x2a := by
    rcases fields.2 with valid | ⟨same,here⟩
    · exact .inl valid
    · cases body with
      | expand => exact .inr ⟨rfl,here⟩
      | extract => exact False.elim ((by decide : extract.offset ≠ expand.offset) same)
  have exceptional : r = expand ∧ off = 0x2a → op = .scalar ⟨.addi 5 0 8192,2⟩ := by
    rintro ⟨rfl,h⟩
    rw [h] at legacy
    have expected : decodeAt expand 0x2a = some (.scalar ⟨.addi 5 0 8192,2⟩) := by decide +kernel
    exact Option.some.inj (legacy.symm.trans expected)
  have jump (d disp) (shape : op = .jal d disp) : d ≠ 0 ∧ disp.toNat % 2 = 0 := by
    rcases full with valid | lui
    · simpa [staticOperands,shape] using valid
    · have eq := (exceptional lui).symm.trans shape
      contradiction
  refine ⟨?_,fun d disp h => (jump d disp h).2⟩
  intro m same
  have profile := same
  obtain ⟨w,ast,old,decoded,projected,bridge⟩ := atAccepted body m profile member
  rw [fields.1.1] at bridge
  cases Option.some.inj bridge
  have len := runtime_width decoded
  have minimum : 2 ≤ w := by
    rw [len]
    simp only [packedWidth]
    split <;> decide
  refine ⟨w,ast,fields.1.2.trans len.symm,minimum,decoded,projected,?_⟩
  intro reference shared
  have sameOp := Crypto.HMACSHA256.RISCV64.hmac_projection_shared w ast op reference projected
    (fun d disp h => (jump d disp h).1) shared
  refine ⟨sameOp,?_⟩
  rcases full with valid | ⟨rfl,offset⟩
  · simpa [staticOperands,sameOp] using valid
  · rw [offset] at decoded
    rw [expandedLui profile decoded] at shared
    contradiction

/-- Finite coverage for the two HKDF routines in the linked HMAC/SHA program. -/
theorem certified_hkdf_decode {base : Addr} {config : Machine} (board : DecodeProfile config)
    {r : Routine} {s : CPU} {op : Op} (linked : r ∈ localBodies) (other : HMACBody r → False)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op) :
    LocalDecodeCertificate base config r s op := by
  simp only [localBodies,List.mem_cons,List.not_mem_nil,or_false] at linked
  rcases linked with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (other .entry)
  · exact False.elim (other .key)
  · exact False.elim (other .finish)
  · exact localCertificate .extract board fetched
  · exact localCertificate .expand board fetched

end Crypto.HKDFSHA256.RISCV64
