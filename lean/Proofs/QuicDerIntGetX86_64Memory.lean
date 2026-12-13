import Proofs.QuicDerIntGetX86_64Steps
import Proofs.QuicDerIntGetBaseline

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

theorem readByteWrite (m : Mem) (p a : Address) (v : Address) :
    (m.writeSize .b p v).read a = if a = p then v.setWidth 8 else m.read a := by
  by_cases e : a = p
  · subst a; simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read, Mem.write]
  · simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_ne, e]

theorem storeOther (m : Mem) (p a v : Address) (n : Nat)
    (outside : ∀ i < n, a ≠ address p i) : (m.writeN p v n).read a = m.read a := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa [address_zero] using outside 0 (by omega))]
    intro i hi
    have e : address (p + 1) i = address p (i + 1) := by
      simp [address, BitVec.ofNat_add]; ac_rfl
    rw [e]
    exact outside (i+1) (by omega)

theorem agreeReadN (m t : Mem) (p : Address) (n : Nat)
    (h : ∀ i < n, t.read (address p i) = m.read (address p i)) : t.readN p n = m.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : t.read p = m.read p := by simpa [address_zero] using h 0 (by omega)
    have tail : t.readN (p+1#64) n = m.readN (p+1#64) n := by
      apply ih
      intro i hi
      have e : address (p + 1#64) i = address p (i + 1) := by
        simp [address, BitVec.ofNat_add]; ac_rfl
      rw [e]
      exact h _ (by omega)
    simp [Mem.readN, first, tail]

def ByteFrame (allowed : Address → Prop) (m t : Mem) : Prop :=
  ∀ a, ¬allowed a → t.read a = m.read a

theorem ByteFrame.refl {allowed : Address → Prop} (m : Mem) : ByteFrame allowed m m := fun _ _ => rfl

theorem ByteFrame.trans {allowed : Address → Prop} {m t u : Mem}
    (mt : ByteFrame allowed m t) (tu : ByteFrame allowed t u) : ByteFrame allowed m u :=
  fun a h => (tu a h).trans (mt a h)

theorem ByteFrame.byte {allowed : Address → Prop} {m : Mem} {p v : Address}
    (h : allowed p) : ByteFrame allowed m (m.writeSize .b p v) := by
  intro a ha
  have apart : a ≠ p := fun eq => ha (eq ▸ h)
  rw [readByteWrite, if_neg apart]

theorem ByteFrame.word {allowed : Address → Prop} {m : Mem} {p v : Address}
    (h : ∀ i < 8, allowed (address p i)) : ByteFrame allowed m (m.writeSize .q p v) :=
  fun _ ha => storeOther _ _ _ _ 8 (fun i hi eq => ha (eq ▸ h i hi))


theorem ByteFrame.mono {P Q : Address → Prop} {m t : Mem}
    (f : ByteFrame P m t) (sub : ∀ a, P a → Q a) : ByteFrame Q m t :=
  fun a h => f a (fun q => h (sub a q))

def OutputRange (p : Public) (e : Extents) (a : Address) : Prop :=
  (region p.next e.next).Contains a ∨ (region p.magnitude e.magnitude).Contains a

theorem outputDisjoint {profile size p ex} (h : Geometry profile size p ex) {r a}
    (hr : r ∈ [region p.input ex.input, p.boundsRegion, region p.stack profile.stack,
      region p.entry size, region p.continuation (returnWidth profile)]) (inside : r.Contains a) :
    ¬ OutputRange p ex a := by
  intro w
  exact w.elim (fun hn => h.disjoint _ (by simp) _ hr _ hn inside)
    (fun hm => h.disjoint _ (by simp) _ hr _ hm inside)

theorem ByteFrame.image {os : OS} {l : Load os.profile} {g : Guest} {m : Mem}
    (entry : Loaded os l g) (frame : ByteFrame (OutputRange (key (os := os) l g.cpu) g.extents) g.cpu.mem m) :
    HasImage l.actualEntry m := by
  intro i hi
  have apart : ¬ OutputRange (key (os := os) l g.cpu) g.extents (address l.actualEntry i) :=
    outputDisjoint entry.geometry (by simp; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (contains_of_index _ entry.geometry.codeValid hi)
  rw [frame _ apart]
  exact entry.imageLoaded i hi

theorem ByteFrame.input {os : OS} {l : Load os.profile} {g : Guest} {m : Mem}
    (entry : Loaded os l g) (frame : ByteFrame (OutputRange (key (os := os) l g.cpu) g.extents) g.cpu.mem m)
    (i : Nat) (hi : i < g.extents.input) :
    m.read (address g.cpu.regs.rdi i) = g.cpu.mem.read (address g.cpu.regs.rdi i) :=
  frame _ (outputDisjoint entry.geometry (by simp; exact Or.inl rfl)
    (contains_of_index _ entry.geometry.inputValid hi))

theorem ByteFrame.stack {os : OS} {l : Load os.profile} {g : Guest} {m : Mem}
    (entry : Loaded os l g) (frame : ByteFrame (OutputRange (key (os := os) l g.cpu) g.extents) g.cpu.mem m) :
    m.readSize .q g.cpu.regs.rsp = callReturn l := by
  rw [← entry.returnWord]
  apply agreeReadN
  intro i hi
  apply frame
  have stackWidth : os.profile.stack = 8 := by cases os <;> rfl
  exact outputDisjoint entry.geometry (by simp; exact Or.inr (Or.inr (Or.inl rfl)))
    (contains_of_index _ entry.geometry.stackValid (by rwa [stackWidth]))

private theorem joinByte (n : Nat) (small : n < 8) (v : BitVec 64) :
    (((v >>> (8 : Nat)) <<< (64 - 8*n)) >>> (64 - 8*n)) <<< (8 : Nat) |||
      (v.setWidth 8).setWidth 64 = (v <<< (64 - 8*(n+1))) >>> (64 - 8*(n+1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi, Bool.true_and]
  by_cases low : i < 8
  · simp [low, show 64 - 8*(n+1) + i < 64 by omega]
  · have cut : 64 - 8*n + (i - 8) = 64 - 8*(n+1) + i := by omega
    have left : ¬ 64 - 8*n + (i-8) < 64 - 8*n := by omega
    have right : ¬ 64 - 8*(n+1) + i < 64 - 8*(n+1) := by omega
    have idx : 8 + (64 - 8*n + (i-8) - (64 - 8*n)) = i := by omega
    rw [cut] at left idx
    simp only [low, left, right, idx, Nat.add_sub_cancel_left, cut, decide_false, decide_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_false]

private theorem writeReadShift (n : Nat) (m : Mem) (a : Val) (v : BitVec 64)
    (count : n ≤ 8) :
    (m.writeN a v n).readN a n = (v <<< (64 - 8*n)) >>> (64 - 8*n) := by
  induction n generalizing m a v with
  | zero =>
    simp only [Mem.readN, Nat.mul_zero, Nat.sub_zero]
    simp
  | succ n ih =>
    have apart (i : Nat) (hi : i < n) : a ≠ address (a + 1) i := by
      intro same
      unfold address at same
      have zero : 1#64 + BitVec.ofNat 64 i = 0 := by bv_omega
      have nat := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reducePow, Nat.reduceMod] at nat
      rw [Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show 1+i < 18446744073709551616 by omega)] at nat
      change 1 + i = 0 at nat
      omega
    have byte : ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a = v.setWidth 8 := by
      rw [storeOther _ _ _ _ _ apart]
      simp [Mem.read, Mem.write]
    change ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).readN (a+1) n <<< (8 : Nat) |||
      (((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a).setWidth 64 = _
    rw [ih _ _ _ (by omega), byte]
    exact joinByte n (by omega) v

theorem readWordWrite (m : Mem) (a v : Val) : (m.writeSize .q a v).readSize .q a = v := by
  simpa [Mem.writeSize, Mem.readSize, Size.bytes] using writeReadShift 8 m a v (by decide)

end Quic.DerIntGet.X86_64
