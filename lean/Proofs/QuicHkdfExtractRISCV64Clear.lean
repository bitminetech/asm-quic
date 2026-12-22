import Proofs.QuicHkdfExtractRISCV64Core
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


structure Clearing (p : Placement) (base : Address) (s z t : RAMMachine)
    (m off k : Nat) (pc : Nat := zeroOff+4) : Prop where
  pos : At p base s t pc
  held : Held p s t
  ret : HasWord t 1 (offset base m)
  dest : HasWord t 10 (offset (stack s) (off+k))
  left : HasWord t 11 (BitVec.ofNat 64 (32-k))
  eight : HasWord t 13 8
  changed : Delta (stack s) off 32 (view p z).byteAt (view p t).byteAt
  filled : ∀ j < k, (view p t).byteAt (offset (stack s) (off+j)) = 0

theorem readSet (p : Placement) (t : RAMMachine) (next : Address) (i : Nat) (v : Address) :
    view p (set t next i v) = view p t := rfl

theorem readSkip (p : Placement) (t : RAMMachine) (x : Address) :
    view p (skipped t x) = view p t := rfl

theorem readJump (p : Placement) (t : RAMMachine) (x y : Address) :
    view p (jumped t x y) = view p t := rfl

theorem zeroOctet (v : rd p t a = 0) (hi : i < 8) : (view p t).byteAt (offset a i) = 0 := by
  have h := mapped_octet (view p t) a i hi
  unfold rd at v
  rw [v] at h
  exact h.symm.trans (by simp)

theorem clearWord (e : Entry p base s perm) (held : Held p s t)
    (changed : Delta (stack s) off 32 (view p z).byteAt (view p t).byteAt)
    (filled : ∀ j < k, (view p t).byteAt (offset (stack s) (off+j)) = 0)
    (lo : 104 ≤ off) (hi : off+32 ≤ 224) (fit : k+8 ≤ 32)
    (ok : writeAt p s (offset (stack s) (off+k)) 8) :
    let u := store p t next (offset (stack s) (off+k)) 8 (0 : Address)
    Held p s u ∧ Delta (stack s) off 32 (view p z).byteAt (view p u).byteAt ∧
      ∀ j < k+8, (view p u).byteAt (offset (stack s) (off+j)) = 0 := by
  have d := storeDelta (t:=t) (next:=next) (d:=(0 : Address)) e ok (by omega) (by omega)
  refine ⟨held.write e ok (by omega) (by omega) (by omega),
    changed.trans (d.widen (floor e) (by omega) (by omega) (by omega)),?_⟩
  intro j hj
  by_cases before : j < k
  · exact (d.kept (k:=off+j) (floor e) (by omega) (by omega) (by omega)).trans (filled j before)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt before)
  have hr : r < 8 := by omega
  rw [← Nat.add_assoc off k r,← offsetPlus (stack s) (off+k) r]
  exact zeroOctet (a:=offset (stack s) (off+k)) (storedWord (t:=t) (next:=next) e ok 0) hr

def zeroWordLog (base sp : Address) (off k : Nat) :=
  [quiet base (zeroOff+4),touch base (zeroOff+8) true (offset sp (off+k)) 8,
    quiet base (zeroOff+12),quiet base (zeroOff+14),quiet base (zeroOff+16)]

theorem clearTest (e : Entry p base s perm) (h : Clearing p base s z t m off k) :
    ∃ u, Path base t [quiet base (zeroOff+4)] u ∧
      Clearing p base s z u m off k (if 32-k < 8 then zeroOff+18 else zeroOff+8) := by
  obtain ⟨p4,a8⟩ := h.pos.bltu (dest:=zeroOff+18) e h.left (.inr (valid 11 (by decide)))
    h.eight (.inr (valid 13 (by decide))) 14 zero4 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32-k < 2^64),
    show (8 : Address).toNat = 8 from rfl] at p4 a8
  by_cases done : 32-k < 8
  · simp only [if_pos done] at p4 a8 ⊢
    exact ⟨_,p4,a8,h.held.jump,h.ret.jump,h.dest.jump,h.left.jump,h.eight.jump,h.changed,h.filled⟩
  · simp only [if_neg done] at p4 a8 ⊢
    exact ⟨_,p4,a8,h.held.skip,h.ret.skip,h.dest.skip,h.left.skip,h.eight.skip,h.changed,h.filled⟩

structure ClearedStep (p : Placement) (base : Address) (s z t : RAMMachine)
    (m off k : Nat) : Prop where
  pos : At p base s t (zeroOff+12)
  held : Held p s t
  ret : HasWord t 1 (offset base m)
  dest : HasWord t 10 (offset (stack s) (off+k))
  left : HasWord t 11 (BitVec.ofNat 64 (32-k))
  eight : HasWord t 13 8
  changed : Delta (stack s) off 32 (view p z).byteAt (view p t).byteAt
  filled : ∀ j < k+8, (view p t).byteAt (offset (stack s) (off+j)) = 0

theorem clearStore (e : Entry p base s perm) (h : Clearing p base s z t m off k (zeroOff+8))
    (lo : 104 ≤ off) (hi : off+32 ≤ 224) (aligned : off % 8 = 0)
    (multiple : k % 8 = 0) (fit : k+8 ≤ 32) :
    ∃ u, Path base t [touch base (zeroOff+8) true (offset (stack s) (off+k)) 8] u ∧
      ClearedStep p base s z u m off k := by
  have a8 := h.pos
  have al : (offset (stack s) (off+k)).toNat % 8 = 0 :=
    (floor e).mod8 (by omega) (by omega)
  have ok := stackWrite (p:=p) (s:=s) (i:=off+k) (n:=8) (by omega) (by decide) al
  obtain ⟨p8,a12⟩ := a8.store8 e h.dest (zero _) (.inr (valid 10 (by decide))) (.inl rfl)
    0 zero8 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) ok al
  rw [show (0 : Address).setWidth (8*8) = (0 : Address) from rfl] at p8 a12
  have obs {a : Address} (u : RAMMachine) (dest : HasWord u 10 a) :
      observe (offset base (zeroOff+8)) (zeroOff+8) u = touch base (zeroOff+8) true a 8 := by
    rw [← reg10 dest];rfl
  rw [obs (a:=offset (stack s) (off+k)) _ h.dest] at p8
  obtain ⟨held,change,fill⟩ := clearWord (next:=offset base (zeroOff+8+4))
    e h.held h.changed h.filled lo hi fit ok
  exact ⟨_,p8,a12,held,h.ret.stored,h.dest.stored,h.left.stored,h.eight.stored,change,fill⟩

theorem clearAdvance (e : Entry p base s perm) (h : ClearedStep p base s z t m off k)
    (fit : k+8 ≤ 32) :
    ∃ u, Path base t [quiet base (zeroOff+12),quiet base (zeroOff+14),quiet base (zeroOff+16)] u ∧
      Clearing p base s z u m off (k+8) := by
  have a12 := h.pos
  obtain ⟨p12,a14⟩ := a12.addi e h.dest (.inr (valid 10 (by decide))) 10
    (valid 10 (by decide)) 8 zero12
  have advance : offset (stack s) (off+k) + sign_extend (m:=64) (8 : BitVec 12) =
      offset (stack s) (off+(k+8)) := incCursor _ _ _ 8
  rw [advance] at p12 a14
  obtain ⟨p14,a16⟩ := a14.addi e (carried a14 h.left (by decide))
    (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) (-8) zero14
  have less : BitVec.ofNat 64 (32-k) + sign_extend (m:=64) (-8 : BitVec 12) =
      BitVec.ofNat 64 (32-(k+8)) := decCount (i:=8) fit
  rw [less] at p14 a16
  obtain ⟨p16,a4⟩ := a16.go (dest:=zeroOff+4) e (-12) zero16
    (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  exact ⟨_,p12.trans (p14.trans p16),a4,
    (heldSet a16 (heldSet a14 h.held (by decide)) (by decide)).jump,
    (carried a16 (carried a14 h.ret (by decide)) (by decide)).jump,
    (carried a16 (written a14 (by decide)) (by decide)).jump,(written a16 (by decide)).jump,
    (carried a16 (carried a14 h.eight (by decide)) (by decide)).jump,h.changed,h.filled⟩

end Quic.HkdfExtract.RISCV64
