import Proofs.QuicDerSigGetX86_64Borrow
import Proofs.QuicDerSigGetX86_64Capacity

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.DerIntGet (address address_add region)
open Quic.DerIntGet.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

def frameAddress (p : Public) : Address := p.sp - 72

theorem frameAsStack (p : Public) (i : Nat) :
    address (frameAddress p) i = address (p.sp - 80) (8+i) := by
  calc
    _ = address (address (p.sp - 80) 8) i := by
      have same : frameAddress p = address (p.sp - 80) 8 := by
        change p.sp - 72#64 = p.sp - 80#64 + 8#64
        bv_omega
      rw [same]
    _ = _ := address_add _ _ _

theorem stackSizes (os : OS) : os.profile.stack = 8 := by cases os <;> rfl

theorem stackValid {os : OS} {p : Public} {e : Extents} (g : Geometry os.profile 210 215 p e) :
    (region (p.sp - 80) 88).Valid := by
  simpa [Public.stack, stackSizes os] using g.valid (p.stack os.profile) (by simp)

theorem stackWritableValid {os : OS} {p : Public} {e : Extents} (g : Geometry os.profile 210 215 p e) :
    p.stackWritable.Valid :=
  Quic.DerIntGet.valid_mono (by decide : 80 ≤ 88) (stackValid g)

theorem stackWrite {os : OS} {p : Public} {e : Extents} (g : Geometry os.profile 210 215 p e)
    {i : Nat} (hi : i + 8 ≤ 72) (m : Mem) (v : Address) :
    ByteFrame p.stackWritable.Contains m (m.writeSize .q (address (frameAddress p) i) v) := by
  apply ByteFrame.word
  intro j hj
  rw [frameAsStack, address_add]
  exact Quic.DerIntGet.contains_of_index _ (stackWritableValid g) (show 8+i+j < 80 by omega)

theorem wordAgreement {m t : Mem} {a : Address} (h : ∀ j < 8, t.read (address a j) = m.read (address a j)) :
    t.readSize .q a = m.readSize .q a :=
  Quic.DerIntGet.X86_64.agreeReadN _ _ _ _ h

theorem readCallerBounds {os : OS} {p : Public} {e : Extents} (g : Geometry os.profile 210 215 p e)
    {m t : Mem} (h : ByteFrame (LocalWrites p e) m t) {i : Nat} (hi : i + 8 ≤ 24) :
    t.readSize .q (address p.bounds i) = m.readSize .q (address p.bounds i) := by
  have valid := g.valid p.boundsRegion (by simp)
  apply wordAgreement
  intro j hj
  rw [address_add]
  have inside := Quic.DerIntGet.contains_of_index p.bounds valid (show i+j < 24 by omega)
  have apart : ¬ LocalWrites p e (address p.bounds (i+j)) := by
    intro write
    rcases write with onStack | onSignature
    · exact g.exclusive (p.stack os.profile) (by simp) p.boundsRegion (by simp) _
        (Quic.DerIntGet.contains_mono (by simp [stackSizes os]) onStack) inside
    · exact g.exclusive (region p.signature e.signature) (by simp) p.boundsRegion (by simp) _ onSignature inside
  exact h _ apart

theorem readReturn {os : OS} {p : Public} {e : Extents} (g : Geometry os.profile 210 215 p e)
    {m t : Mem} (h : ByteFrame (LocalWrites p e) m t) :
    t.readSize .q p.sp = m.readSize .q p.sp := by
  have start : address (p.sp - 80) 80 = p.sp := by
    change p.sp - 80#64 + 80#64 = p.sp
    bv_omega
  apply wordAgreement
  intro j hj
  apply h
  rw [← start, address_add]
  have wordValid := stackValid g
  have asNat := Quic.DerIntGet.add_toNat _ wordValid (show 80+j < 88 by omega)
  intro touched
  rcases touched with onStack | onSignature
  · change _ ∧ (address (p.sp - 80) (80+j)).toNat < (p.sp - 80).toNat + 80 at onStack
    omega
  · have inStack := Quic.DerIntGet.contains_of_index _ wordValid (show 80+j < 88 by omega)
    exact g.writableDisjoint.2.2 _ onSignature
      (by simpa [Public.stack, stackSizes os] using inStack)

theorem readInputByte {os : OS} {p : Public} {e : Extents} (g : Geometry os.profile 210 215 p e)
    {m t : Mem} (h : ByteFrame (LocalWrites p e) m t) {i : Nat} (hi : i < e.input) :
    t.read (address p.input i) = m.read (address p.input i) := by
  have range := g.valid (region p.input e.input) (by simp)
  exact h _ (callerFrameOutside g (Or.inl rfl) (Quic.DerIntGet.contains_of_index _ range hi))

theorem readOtherWord (m : Mem) (f v : Address) {a b : Nat}
    (far : a + 8 ≤ b ∨ b + 8 ≤ a) (smallA : a ≤ 72) (smallB : b ≤ 72) :
    (m.writeSize .q (address f a) v).readSize .q (address f b) =
      m.readSize .q (address f b) := by
  apply wordAgreement
  intro j hj
  change (m.writeN (address f a) v 8).read (address (address f b) j) = _
  apply Quic.DerIntGet.X86_64.storeOther
  intro i hi
  rw [address_add, address_add]
  intro equal
  have equalIndex : BitVec.ofNat 64 (b+j) = BitVec.ofNat 64 (a+i) := by
    change f + BitVec.ofNat 64 (b+j) = f + BitVec.ofNat 64 (a+i) at equal
    bv_omega
  have eq := congrArg BitVec.toNat equalIndex
  have low : b+j < 2^64 := by omega
  have high : a+i < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt high] at eq
  omega

end Quic.DerSigGet.X86_64
