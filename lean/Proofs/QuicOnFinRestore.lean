import Proofs.QuicOnFinMemory

namespace Quic.OnFin
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect collect_eq)
open Quic.FinishedMac (Outside)

variable {low dst a : Addr} {p : Args} {size n i j : Nat} {m u t v : Reader}

/-- The prefix of the original digest restored so far. The rest is the memory
returned by the Finished MAC call, including the computed MAC on the stack. -/
structure Restored (a : Addr) (m u t : Reader) (i : Nat) : Prop where
  bytes : ∀ k < i, t (atByte a k) = m (atByte a k)
  frame : Outside a i u t

theorem indexNat (fit : a.toNat + n ≤ 2^64) (hi : i < n) :
    (atByte a i).toNat = a.toNat + i := by
  rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Restored.zero (a : Addr) (m u : Reader) : Restored a m u u 0 := by
  exact ⟨by intro k hk;omega,fun _ _ => rfl⟩

theorem Restored.extend (r : Restored a m u t i) (fit : a.toNat+32 ≤ 2^64)
    (room : i+j ≤ 32) (pos : i < 32)
    (write : ∀ k < j, v (atByte (atByte a i) k) = m (atByte (atByte a i) k))
    (frame : Outside (atByte a i) j t v) :
    Restored a m u v (i+j) := by
  constructor
  · intro k hk
    by_cases h : k < i
    · rw [frame _ (by rw [within,indexNat fit pos,indexNat fit (show k < 32 by omega)];omega)]
      exact r.bytes k h
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [← plus]
      exact write _ (by omega)
  · intro b hb
    rw [within] at hb
    rw [frame _ (by rw [within,indexNat fit pos];omega)]
    exact r.frame _ (by unfold within;omega)

theorem Buffers.fit (b : Buffers low size p) : (p.tls+616).toNat+32 ≤ 2^64 := by
  have h := b.tls.bound
  change (atByte p.tls 616).toNat+32 ≤ 2^64
  rw [indexNat h (by decide)]
  omega

theorem Restored.keep (h : Restored a m u t i) (le : i ≤ 32) {b : Addr}
    (away : ¬within a 32 b) : t b = u b :=
  h.frame _ (fun w => away ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left le _)⟩)

theorem recovered (b : Buffers low size p) (r : Restored (p.tls+616) m u t 32)
    (old : Produced low size p n m u dst)
    (spot : ∀ i < 32, within low size (atByte dst i)) :
    Outside low size m t ∧ collect t dst 32 = (Quic.FinishedMac.reference (inputs p n m)).mac := by
  constructor
  · intro a ha
    by_cases h : within (p.tls+616) 32 a
    · let i := a.toNat-(p.tls+616).toNat
      have hi : i < 32 := by unfold i;have := h.2;omega
      have eq : atByte (p.tls+616) i = a := by
        apply BitVec.eq_of_toNat_eq
        rw [indexNat b.fit hi]
        exact Nat.add_sub_of_le h.1
      rw [← eq]
      exact r.bytes i hi
    · exact (r.frame _ h).trans (old.frame _ ha h)
  · refine (collect_eq ?_).trans old.mac
    intro i hi
    exact r.frame _ (fun w => b.tls.apart _ (b.digest w) (spot _ hi))

end Quic.OnFin

#print axioms Quic.OnFin.recovered
