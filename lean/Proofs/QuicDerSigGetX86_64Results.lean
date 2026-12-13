import Proofs.QuicDerSigGetX86_64Setup

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_add callReturn region slice)
open Quic.DerIntGet.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem integerPublication {p : Public} {m : Mem} {ret : Address} {start slot : Nat}
    (count : p.bytes.length = p.count) (startPos : 0 < start) (startBound : start ≤ p.count)
    (max : p.count ≤ 72) (published : IntegerOutput (integerPublic p ret start slot) m) :
    let next := (m.readSize .q (address (frameAddress p) 32)).toNat
    next ≤ p.count ∧
    (next = 0 → (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩) ∧
    (0 < next → ∃ scalar,
      (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨next, some scalar⟩ ∧
      slice m.read (address p.signature slot) 32 = scalar) := by
  let suffix := (p.bytes.take p.count).drop start
  have suffixLen : suffix.length = p.count - start := by simp [suffix, count]
  have wordAddress := frameAsStack p 32
  change (match (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 with
    | none => True
    | some v => m.readSize .q (address (p.sp - 80) 40) = BitVec.ofNat 64 v.next ∧
        match v.magnitude with
        | none => True
        | some bytes => slice m.read (address p.signature slot) 32 = bytes ∧
          Quic.DerIntGet.CanonicalPrefix suffix bytes (v.next - start)) at published
  rw [← wordAddress] at published
  cases decoded : Quic.DerIntGet.parse suffix with
  | none =>
    have eq : (Quic.DerIntGet.reference p.bytes p.count start 8 32).2 = some ⟨0, none⟩ := by
      unfold Quic.DerIntGet.reference
      simp only [Nat.lt_irrefl, or_self, if_false, ← show suffix = (p.bytes.take p.count).drop start from rfl, decoded]
    rw [eq] at published
    have zero : (m.readSize .q (address (frameAddress p) 32)).toNat = 0 := by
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
    have next : (m.readSize .q (address (frameAddress p) 32)).toNat = start + used := by
      rw [published.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    dsimp only
    rw [next]
    refine ⟨bound, ?_, fun _ => ⟨value, eq, published.2.1⟩⟩
    intro impossible
    omega

theorem integerWriteScope {q : Quic.DerIntGet.Public} {a : Address}
    (h : Quic.DerIntGet.Published q a) :
    (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a := by
  unfold Quic.DerIntGet.Published at h
  split at h
  · contradiction
  · exact h.imp id And.right

theorem integerScope {os : OS} {p : Public} {e : Extents} (geometry : Geometry os.profile 210 215 p e)
    {ret : Address} {start slot : Nat} (enough : 64 ≤ p.signatureCapacity) (offset : slot = 0 ∨ slot = 32)
    {a : Address} (h : Quic.DerIntGet.Published (integerPublic p ret start slot) a) :
    LocalWrites p e a := by
  have sigValid := geometry.valid (region p.signature e.signature) (by simp)
  have extent := Nat.le_trans enough geometry.declared.2.2
  rcases integerWriteScope h with next | magnitude
  · exact Or.inl (containedAt (stackWritableValid geometry) (by decide : 40+8 ≤ 80) (by decide) next)
  · apply Or.inr
    have fit : slot+32 ≤ e.signature := by rcases offset with rfl | rfl <;> omega
    exact containedAt sigValid fit (by decide) magnitude

theorem calleeKeepsStackWord {os : OS} {p : Public} {e : Extents}
    (geometry : Geometry os.profile 210 215 p e)
    {ret : Address} {start slot i : Nat} {m t : Mem}
    (enough : 64 ≤ p.signatureCapacity) (offset : slot = 0 ∨ slot = 32)
    (slotValid : i+8 ≤ 72) (apart : i+8 ≤ 32 ∨ 40 ≤ i)
    (frame : ByteFrame (Quic.DerIntGet.Published (integerPublic p ret start slot)) m t) :
    t.readSize .q (address (frameAddress p) i) = m.readSize .q (address (frameAddress p) i) := by
  let f := p.sp - 80
  have stack := stackValid geometry
  have active := Quic.DerIntGet.add_toNat f stack (by decide : 40 < 88)
  apply wordAgreement
  intro j hj
  rw [address_add, frameAsStack]
  have asNat := Quic.DerIntGet.add_toNat f stack (show 8+(i+j) < 88 by omega)
  apply frame
  intro write
  rcases integerWriteScope write with onNext | onScalar
  · change (address f 40).toNat ≤ (address f (8+(i+j))).toNat ∧
      (address f (8+(i+j))).toNat < (address f 40).toNat + 8 at onNext
    omega
  · have inside := (integerScope geometry enough offset write)
    have onStack := Quic.DerIntGet.contains_of_index _ stack (show 8+(i+j) < 88 by omega)
    have scope : (p.stack os.profile).Contains (address f (8+(i+j))) := by
      simpa [Public.stack, stackSizes os] using onStack
    have sigValid := geometry.valid (region p.signature e.signature) (by simp)
    have ext := Nat.le_trans enough geometry.declared.2.2
    have fit : slot+32 ≤ e.signature := by rcases offset with rfl | rfl <;> omega
    exact geometry.writableDisjoint.2.2 _ (containedAt sigValid fit (by decide) onScalar) scope

theorem pushKeepsStackWord (p : Public) (s : Cpu) (link dest : Address)
    (rsp : s.regs.rsp = frameAddress p) {i : Nat} (bound : i+8 ≤ 72) :
    (jumpCall s link dest).mem.readSize .q (address (frameAddress p) i) =
      s.mem.readSize .q (address (frameAddress p) i) := by
  have stack : s.regs.rsp - 8 = p.sp - 80 := by
    rw [rsp]
    change p.sp - 72#64 - 8#64 = p.sp - 80#64
    bv_omega
  change (s.mem.writeSize .q (s.regs.rsp - 8) link).readSize .q (address (frameAddress p) i) = _
  rw [stack, frameAsStack p i]
  simpa only [Quic.DerIntGet.address_zero] using
    (readOtherWord s.mem (p.sp - 80) link (a := 0) (b := 8+i)
      (Or.inl (by omega)) (by decide) (by omega))

end Quic.DerSigGet.X86_64
