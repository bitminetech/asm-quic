import Proofs.QuicDerSigGetRISCV64Publication
import Proofs.QuicDerSigGetComposition

set_option maxRecDepth 1000000

namespace Quic.DerSigGet.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.DerIntGet (address address_zero region slice)

theorem acceptedFormula {p : Public} (count : p.bytes.length = p.count)
    (bounded : 8 ≤ p.count ∧ p.count ≤ 72) (head : sequencePassed p) :
    read p.bytes =
      match (Quic.DerIntGet.reference p.bytes p.count 2 8 32).2 with
      | some ⟨next, some r⟩ =>
        match (Quic.DerIntGet.reference p.bytes p.count next 8 32).2 with
        | some ⟨last, some s⟩ => ⟨last == p.count, some r, some s⟩
        | _ => ⟨false, some r, none⟩
      | _ => ⟨false, none, none⟩ := by
  rw [← integer_results]
  have goodCount : ¬(p.bytes.length < 8 ∨ 72 < p.bytes.length) := by rw [count]; omega
  have present : 0 < p.bytes.length := by rw [count]; omega
  have tag : p.bytes[0]? = some 48 := by
    rw [List.getElem?_eq_getElem present]
    congr 1
    have nat := head.1
    unfold tagPassed at nat
    rw [List.getElem?_eq_getElem present, Option.getD_some] at nat
    have eq : p.bytes[0].toBitVec = (48 : UInt8).toBitVec := BitVec.eq_of_toNat_eq nat
    exact congrArg UInt8.ofBitVec eq
  have length :
      (p.bytes[1]?.getD 0).toNat = p.bytes.length - 2 := by
    rw [count]
    exact head.2
  unfold fromIntegerResults
  rw [if_neg goodCount, if_neg (fun bad => bad.elim (fun e => e tag) (fun e => e length)), count]
  cases h : (Quic.DerIntGet.reference p.bytes p.count 2 8 32).2 with
  | none => rfl
  | some v => cases v with | mk next opt => cases opt <;> rfl

def integerNext (p : Public) (start : Nat) : Nat :=
  ((Quic.DerIntGet.reference p.bytes p.count start 8 32).2.map (·.next)).getD 0

theorem rejectedFormula {p : Public} (count : p.bytes.length = p.count)
    (invalid : (p.count < 8 ∨ 72 < p.count) ∨ ¬sequencePassed p) :
    read p.bytes = ⟨false, none, none⟩ := by
  rw [← integer_results]
  unfold fromIntegerResults
  by_cases badSize : p.count < 8 ∨ 72 < p.count
  · have bad : p.bytes.length < 8 ∨ 72 < p.bytes.length := by rwa [count]
    rw [if_pos bad]
  · have within : ¬(p.bytes.length < 8 ∨ 72 < p.bytes.length) := by rwa [count]
    have bad : p.bytes[0]? ≠ some 48 ∨ (p.bytes[1]?.getD 0).toNat ≠ p.bytes.length - 2 := by
      by_cases tag : p.bytes[0]? = some 48
      · apply Or.inr
        intro len
        apply invalid.resolve_left badSize
        refine ⟨?_, ?_⟩
        · unfold tagPassed
          rw [tag]
          decide
        · rw [← count]
          exact len
      · exact Or.inl tag
    rw [if_neg within, if_pos bad]

def PublicationWrites (p : Public) (a : Address) : Prop :=
  p.stackWritable.Contains a ∨ (region p.found 8).Contains a ∨
    ((read p.bytes).r.isSome ∧ (region p.signature 32).Contains a) ∨
    ((read p.bytes).s.isSome ∧ (region (address p.signature 32) 32).Contains a)

theorem exactScalarFrame {g : Invocation} {p : Public} {e : Extents}
    (geometry : Geometry .linuxRV 220 244 p e) {ret : Address} {start slot : Nat} {m t : RAMMachine}
    (which : slot = 0 ∨ slot = 32)
    (frame : ByteFrame g (Quic.DerIntGet.Published (integerPublic p ret start slot)) m t)
    (scalar : ∀ v, (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some v → v.magnitude.isSome →
      if slot = 0 then (read p.bytes).r.isSome else (read p.bytes).s.isSome) :
    ByteFrame g (PublicationWrites p) m t := by
  apply frame.mono
  intro a wrote
  unfold Quic.DerIntGet.Published at wrote
  cases outcome : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 with
  | none =>
    change (match (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 with
      | none => False | some _ => _) at wrote
    rw [outcome] at wrote
    contradiction
  | some v =>
    change (match (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 with
      | none => False | some _ => _) at wrote
    rw [outcome] at wrote
    rcases wrote with next | ⟨magn, hit⟩
    · exact Or.inl (containedAt (stackValid geometry) (by decide : 32+8 ≤ 80) (by decide) next)
    · obtain rfl | rfl := which
      · have published := scalar v outcome magn
        exact Or.inr (Or.inr (Or.inl ⟨published, by
          change (region (address p.signature 0) 32).Contains a at hit
          simpa only [address_zero] using hit⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨scalar v outcome magn, hit⟩))

theorem scalarSliceOfFrame {g : Invocation} {p : Public} {e : Extents}
    (geometry : Geometry .linuxRV 220 244 p e) {m t : RAMMachine} {slot : Nat}
    (enoughFound : 8 ≤ p.foundCapacity) (enoughSig : 64 ≤ p.signatureCapacity)
    (which : slot = 0 ∨ slot = 32)
    (frame : ByteFrame g (fun a => p.stackWritable.Contains a ∨ (region p.found 8).Contains a) m t) :
    slice (liveByte g t) (address p.signature slot) 32 = slice (liveByte g m) (address p.signature slot) 32 := by
  unfold slice
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have ext := Nat.le_trans enoughSig geometry.declared.2.2
  have sigValid := geometry.valid (region p.signature e.signature) (by simp)
  have fit : slot+32 ≤ e.signature := by rcases which with rfl | rfl <;> omega
  rw [Quic.DerIntGet.address_add]
  have inSig := Quic.DerIntGet.contains_of_index _ sigValid (show slot+j < e.signature by omega)
  apply congrArg UInt8.ofBitVec
  apply frame
  intro changed
  rcases changed with stack | found
  · apply geometry.writableDisjoint.2.2 _ inSig
    exact stack
  · exact geometry.writableDisjoint.1 _
      (Quic.DerIntGet.contains_mono (Nat.le_trans enoughFound geometry.declared.2.1) found) inSig

theorem integerWriteScope {q : Quic.DerIntGet.Public} {a : Address}
    (h : Quic.DerIntGet.Published q a) :
    (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a := by
  unfold Quic.DerIntGet.Published at h
  split at h
  · contradiction
  · exact h.imp id And.right

theorem secondKeepsFirst {g : Invocation} {p : Public} {e : Extents}
    (geometry : Geometry .linuxRV 220 244 p e) {m t : RAMMachine} {ret : Address} {start : Nat}
    (enough : 64 ≤ p.signatureCapacity)
    (frame : ByteFrame g (Quic.DerIntGet.Published (integerPublic p ret start 32)) m t) :
    slice (liveByte g t) p.signature 32 = slice (liveByte g m) p.signature 32 := by
  unfold slice
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have ext := Nat.le_trans enough geometry.declared.2.2
  have sigValid := geometry.valid (region p.signature e.signature) (by simp)
  have inSig := Quic.DerIntGet.contains_of_index _ sigValid (show j < e.signature by omega)
  apply congrArg UInt8.ofBitVec
  apply frame
  intro changed
  rcases integerWriteScope changed with stack | scalar
  · have writable := containedAt (stackValid geometry) (by decide : 32+8 ≤ 80) (by decide) stack
    apply geometry.writableDisjoint.2.2 _ inSig
    exact writable
  · have lo := Quic.DerIntGet.add_toNat p.signature sigValid (show j < e.signature by omega)
    have hi := Quic.DerIntGet.add_toNat p.signature sigValid (show 32 < e.signature by omega)
    change (address p.signature 32).toNat ≤ (address p.signature j).toNat ∧ _ at scalar
    omega

end Quic.DerSigGet.RISCV64
