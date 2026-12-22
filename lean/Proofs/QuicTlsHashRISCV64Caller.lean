import Proofs.QuicTlsHashRISCV64Prepare

noncomputable section
namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {q : Scope} {p : Placement} {m : Machine} {s : CPU}


variable {base : Addr} {perm : Rights}
open Crypto.Reference (ByteList)
open Crypto.ARM64.Imported (address_reconstruct)
attribute [local irreducible] Crypto.RISCV64.image

def message (p : Placement) (m : Machine) : ByteList :=
  ⟨7464,24,(dataBytes p m (tlsPointer m + 704 + 24) (countAt p m)).toByteArray⟩

theorem count : (message p m).bytes.size = countAt p m := by simp [message,dataBytes]

theorem offset {a b : Addr} {n : Nat} (hit : inside a b n) :
    ∃ j < n, b + BitVec.ofNat 64 j = a := by
  refine ⟨(a-b).toNat,?_,address_reconstruct _ _⟩
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hit.1)]
  obtain ⟨_,_⟩ := hit
  omega

theorem owned {a b : Addr} {n : Nat} (p : Placement) (hit : inside a b n) :
    owns p b n (p.physical a).toNat := by
  obtain ⟨j,hj,rfl⟩ := offset hit
  exact ⟨j,hj,rfl⟩

theorem read_transcript (e : Entry p base m perm) (h : Match (scope p base m) (start p base m) s)
    (i : Nat) (hi : i < 7464) :
    s.mem.read8 (tlsPointer m + 704 + BitVec.ofNat 64 i) =
      (view p m).byteAt (tlsPointer m + 704 + BitVec.ofNat 64 i) :=
  (h.mirror _).symm.trans (view_agrees (prefix_allowed (entered_frame e.toEntryConditions)) _ (e.inputSeparate i hi))

theorem header (e : Entry p base m perm) (h : Match (scope p base m) (start p base m) s)
    (i : Nat) (hi : i ≤ 16) :
    s.mem.read64 (s.reg 10 + BitVec.ofNat 64 i) =
      mappedBytes (view p m) (tlsPointer m + 704 + BitVec.ofNat 64 i) 8 := by
  rw [reg10 h,← readValue_eight,← h.mirror.read]
  exact header_read e.toEntryConditions i hi

private theorem byteAt (p : Placement) (m : Machine) (addr : Addr) (n i : Nat) (hi : i < n) :
    (view p m).byteAt (addr + BitVec.ofNat 64 i) = ((dataBytes p m addr n).toByteArray.get! i).toBitVec := by
  have fit : i < (List.range n).length := by simpa
  simp [ByteArray.get!,dataBytes]
  rw [List.getElem?_eq_getElem fit]
  simp

theorem payload (e : Entry p base m perm) (h : Match (scope p base m) (start p base m) s)
    (i : Fin (message p m).bytes.size) :
    s.mem.read8 (s.reg 10+BitVec.ofNat 64 ((message p m).offset + i.val)) =
      ((message p m).bytes.get! i.val).toBitVec := by
  have small := Nat.lt_of_lt_of_eq i.isLt (count (p := p) (m := m))
  have bound : countAt p m ≤ 7440 := e.layout.2.2.2.2.2.2.2.1
  change s.mem.read8 (s.reg 10 + BitVec.ofNat 64 (24 + i.val)) = _
  rw [reg10 h,read_transcript e h (24 + i.val) (by omega),BitVec.ofNat_add,← BitVec.add_assoc]
  exact byteAt p m (tlsPointer m + 704 + 24) _ _ small

theorem stack (h : Match (scope p base m) (start p base m) s) :
    entryStack s = stackPointer m - 592 := by
  unfold entryStack
  rw [reg2 h,frameBase,BitVec.sub_sub]
  rfl

theorem caller (e : Entry p base m perm) :
    CallerEntry (target .current base) (cpu p base m perm) (message p m) 7464 := by
  let u := cpu p base m perm
  let c := start p base m
  let bytes := (view p c).byteAt
  have h := matched e
  have lower := e.stackLower
  have align := e.stackAligned
  have lo := stack_nat e.toEntryConditions
  have te := e.codeExtent
  have al := e.baseAligned
  obtain ⟨ai,ao,vi,vo,apart,sz,off,bound,_,_⟩ := e.layout
  have small : (message p m).bytes.size ≤ 7440 := by rw [count]; exact bound
  have imageSep (a : Addr) (ha : inside a (target .current base) Crypto.RISCV64.image.size) :
      ¬ allowedWrites p m (p.physical a).toNat := by
    obtain ⟨i,hi,rfl⟩ := offset ha
    exact e.shaSeparate _ hi
  have inputSep (a : Addr) (ha : inside a (tlsPointer m + 704) 7464) :
      ¬ allowedWrites p m (p.physical a).toNat := by
    obtain ⟨i,hi,rfl⟩ := offset ha
    exact e.inputSeparate _ hi
  refine ⟨⟨Nat.le_refl 24,by change 24 % 8 = 0; decide,by change 24 ≤ 7464; decide,small⟩,by change 7464 < 2^64; decide,
    Nat.le_refl 7464,by omega,?_,?_,?_,?_,?_,?_,?_,?_,e.shaExtent,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    payload e h,rfl,?_,e.shaAligned,e.imageRead bytes,e.textExecute bytes,e.imageReadOnly bytes⟩
  · rw [reg10 h]; exact ai
  · rw [reg11 h]; exact ao
  · rw [reg2 h]; omega
  · rw [reg2 h]; omega
  · rw [reg1 h,BitVec.toNat_add,show (40 : Addr).toNat = 40 from rfl]
    change base.toNat + 36 + 47468 < 2^64 at te
    rw [Nat.mod_eq_of_lt (show base.toNat + 40 < 2^64 by omega)]; omega
  · change (u.reg 10).toNat + 7464 ≤ 2^64
    rw [reg10 h]; exact vi
  · change (u.reg 11).toNat + 32 ≤ 2^64
    rw [reg11 h]; exact vo
  · change (entryStack u).toNat + 480 ≤ 2^64
    rw [stack h,BitVec.toNat_sub_of_le (show (592 : Addr) ≤ stackPointer m from BitVec.le_def.mpr lower),show (592 : Addr).toNat = 592 from rfl]; omega
  · intro a pair
    simp only [Crypto.Baseline.Region.Contains,callerOutput,callerInput,reg11 h,reg10 h] at pair
    omega
  · intro a pair
    simp only [callerOutput,callerStack,reg11 h,stack h] at pair
    obtain ⟨i,hi,rfl⟩ := offset pair.1
    exact e.digestSeparate i hi (owned p pair.2)
  · intro a pair
    simp only [callerOutput,reg11 h] at pair
    exact imageSep a pair.2 (.inr (.inr (owned p pair.1)))
  · intro a pair
    simp only [callerStack,callerInput,stack h,reg10 h] at pair
    exact inputSep a pair.2 (.inr (.inl (owned p pair.1)))
  · intro a pair
    simp only [callerStack,stack h] at pair
    exact imageSep a pair.2 (.inr (.inl (owned p pair.1)))
  · intro a ha
    simp only [callerInput,reg10 h] at ha
    exact e.reads bytes a (.inl (.inl ha))
  · intro a ha
    simp only [callerStack,stack h] at ha
    exact e.reads bytes a (.inr (.inl ha))
  · intro a ha
    simp only [callerStack,stack h] at ha
    exact e.writes bytes a (.inl ha)
  · intro a ha
    simp only [callerOutput,reg11 h] at ha
    exact e.writes bytes a (.inr ha)
  · have zero := header e h 0 (by decide)
    simp at zero
    exact zero.trans sz
  · exact (header e h 8 (by decide)).trans off
  · rw [count]
    exact (header e h 16 (by decide)).trans (by simp [countAt])
  · intro i hi
    exact (h.mirror _).symm.trans ((view_agrees (prefix_allowed (entered_frame e.toEntryConditions))
      _ (e.shaSeparate i hi)).trans (e.shaLoaded i hi))

#print axioms caller
end Quic.TlsHash.RISCV64.Native
