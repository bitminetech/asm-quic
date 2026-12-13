import Proofs.QuicDerSigGetARM64Return

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (address slice region)
open Quic.DerIntGet.ARM64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem integerPublication {p : Public} {t : State} {ret : Address} {start slot : Nat}
    (count : p.bytes.length = p.count) (startPos : 0 < start) (startBound : start ≤ p.count)
    (max : p.count ≤ 72) (sp : t.sp = p.sp - 80)
    (published : IntegerOutput (integerPublic p ret start slot) t) :
    let next := (t.mem.read64 (address t.sp 48)).toNat
    next ≤ p.count ∧
    (next = 0 →
      (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩) ∧
    (0 < next → ∃ scalar,
      (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨next, some scalar⟩ ∧
      slice t.mem.read8 (address p.signature slot) 32 = scalar) := by
  let suffix := (p.bytes.take p.count).drop start
  have suffixLen : suffix.length = p.count - start := by simp [suffix, count]
  change (match (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 with
    | none => True
    | some v => t.mem.read64 (address (p.sp - 80) 48) = BitVec.ofNat 64 v.next ∧
        match v.magnitude with
        | none => True
        | some bytes => slice t.mem.read8 (address p.signature slot) 32 = bytes ∧
          Quic.DerIntGet.CanonicalPrefix suffix bytes (v.next - start)) at published
  rw [← sp] at published
  cases decoded : Quic.DerIntGet.parse suffix with
  | none =>
    have eq : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩ := by
      unfold Quic.DerIntGet.reference
      simp only [Nat.lt_irrefl, or_self, if_false, ← show suffix = (p.bytes.take p.count).drop start from rfl, decoded]
    rw [eq] at published
    have zero : (t.mem.read64 (address t.sp 48)).toNat = 0 := by
      rw [published.1]
      decide
    simp [zero, eq]
  | some result =>
    obtain ⟨used, value⟩ := result
    have eq : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 =
        some ⟨start + used, some value⟩ := by
      unfold Quic.DerIntGet.reference
      simp only [Nat.lt_irrefl, or_self, if_false, ← show suffix = (p.bytes.take p.count).drop start from rfl, decoded]
    rw [eq] at published
    have usedBound := (Quic.DerIntGet.parse_canonical decoded).2.1
    rw [suffixLen] at usedBound
    have bound : start + used ≤ p.count := by omega
    have small : start + used < 2^64 := by omega
    have next : (t.mem.read64 (address t.sp 48)).toNat = start + used := by
      rw [published.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    dsimp only
    rw [next]
    refine ⟨bound, ?_, fun _ => ⟨value, eq, published.2.1⟩⟩
    intro impossible
    omega

theorem firstScalarStable {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {m t : Memory} {start : Nat} {ret : Address}
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (writes : let q := integerPublic (key (os := os) l g.state) ret start 32
      ByteFrame (fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a) m t) :
    let p := key (os := os) l g.state
    slice t.read8 p.signature 32 = slice m.read8 p.signature 32 := by
  let p := key (os := os) l g.state
  let f := p.sp - 80
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have stack : p.stack os.profile = region f 80 := by simp [f, Public.stack, size]
  have stackValid : (region f 80).Valid := stack ▸ h.geometry.valid _ (by simp [p])
  have sigValid : (region p.signature g.extents.signature).Valid := h.geometry.valid _ (by simp [p])
  have extent := Nat.le_trans enough h.geometry.declared.2.2
  have next := Quic.DerIntGet.add_toNat f stackValid (by decide : 48 < 80)
  have second := Quic.DerIntGet.add_toNat p.signature sigValid (by omega : 32 < g.extents.signature)
  change slice t.read8 p.signature 32 = slice m.read8 p.signature 32
  unfold slice
  apply List.map_congr_left
  intro i hi
  have il : i < 32 := List.mem_range.mp hi
  apply congrArg UInt8.ofBitVec
  apply writes.read8
  intro hit
  rcases hit with onStack | onScalar
  · change (address f 48).toNat ≤ (address p.signature i).toNat ∧
      (address p.signature i).toNat < (address f 48).toNat + 8 at onStack
    have inside : (region f 80).Contains (address p.signature i) := by
      change f.toNat ≤ (address p.signature i).toNat ∧ (address p.signature i).toNat < f.toNat + 80
      omega
    exact h.geometry.writableDisjoint.2.2 _
      (Quic.DerIntGet.contains_of_index _ sigValid (by omega)) (stack.symm ▸ inside)
  · change (address p.signature 32).toNat ≤ (address p.signature i).toNat ∧
      (address p.signature i).toNat < (address p.signature 32).toNat + 32 at onScalar
    have first := Quic.DerIntGet.add_toNat p.signature sigValid (by omega : i < g.extents.signature)
    omega

end Quic.DerSigGet.ARM64
