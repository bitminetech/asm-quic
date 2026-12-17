import Proofs.QuicShellBindRegions

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.ShellSockaddr (OS Within nativeLength nativeFamily)
open Quic.ShellSockaddr (Family)
open Quic.ShellBind (Replies)

structure Writer (S : Type) where
  get : S → Nat → Option (BitVec 8)
  put : S → Address → BitVec 8 → S
  frame : S → S → Prop
  refl : ∀ s, frame s s
  extend : ∀ s t a b, frame s t → frame s (put t a b)
  hit : ∀ s a b, get (put s a b) a.toNat = some b
  outside : ∀ s a b i, i ≠ a.toNat → get (put s a b) i = get s i

variable {S : Type} {a : Profile} {p : Key} {off : Nat}

theorem Writer.fill (m : Writer S) (s t : S) (prior : m.frame s t)
    (addr : Nat → Address) (value : Nat → BitVec 8) (n : Nat)
    (sep : ∀ i < n, ∀ j < n, addr i = addr j → i = j) :
    ∃ u, m.frame s u ∧ (∀ i < n, m.get u (addr i).toNat = some (value i)) ∧
      ∀ k, (∀ i < n, k ≠ (addr i).toNat) → m.get u k = m.get t k := by
  induction n with
  | zero => exact ⟨t,prior,by simp,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,ok,wrote,same⟩ := ih (fun i hi j hj => sep i (by omega) j (by omega))
    refine ⟨m.put u (addr n) (value n),m.extend _ _ _ _ ok,?_,?_⟩
    · intro i hi
      by_cases he : i = n
      · subst i;exact m.hit _ _ _
      rw [m.outside _ _ _ _ (fun eq => he (sep i hi n (by omega) (BitVec.eq_of_toNat_eq eq)))]
      exact wrote i (by omega)
    · intro i away
      rw [m.outside _ _ _ _ (away n (by omega))]
      exact same _ (fun j hj => away j (by omega))

theorem plusInj (base : Address) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (eq : plus base i = plus base j) : i = j := by
  have same := congrArg (fun x => (x-base).toNat) eq
  simp only [plus,BitVec.add_comm base,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at same
  exact same

def nativeByte (os : OS) (f : Family) (env : Replies) (i : Nat) :=
  if i = 0 then BitVec.ofNat 8 (if os = .macos then nativeLength f else nativeFamily os f)
  else if i = 1 then BitVec.ofNat 8 (if os = .macos then nativeFamily os f else 0)
  else env.source i

def sizeByte (f : Family) (i : Nat) := if i = 0 then BitVec.ofNat 8 (nativeLength f) else 0

theorem Writer.supply (m : Writer S) (s : S) {map : Address → Address}
    (loc : ∀ i < 36, ∀ j < 36, map (plus (addr a p) i) = map (plus (addr a p) j) → i = j)
    (os : OS) (fd : Word) (f : Family) (env : Replies) :
    ∃ u, m.frame s u ∧
      (∀ i < 32, m.get u (map (plus (addr a p) i)).toNat = some (nativeByte os f env i)) ∧
      (∀ i < 4, m.get u (map (plus (lenPtr a p) i)).toNat = some (sizeByte f i)) ∧
      ∀ k, (∀ x, supplied a p (.provider (.name fd f 32)) x → k ≠ (map x).toNat) →
        m.get u k = m.get s k := by
  have ptr (i : Nat) : plus (lenPtr a p) i = plus (addr a p) (32+i) := by
    simp only [lenPtr,lenOffset,addr,plus,BitVec.ofNat_add,BitVec.add_assoc]
  obtain ⟨u,ok,wrote,away⟩ := m.fill s s (m.refl _) _
    (fun i => if i < 32 then nativeByte os f env i else sizeByte f (i-32)) 36 loc
  refine ⟨u,ok,?_,?_,?_⟩
  · intro i hi
    rw [wrote i (by omega),if_pos hi]
  · intro i hi
    rw [ptr,wrote _ (by omega),if_neg (by omega)]
    simp
  · intro k out
    apply away
    intro i hi
    apply out
    by_cases small : i < 32
    · exact Or.inl ⟨i,small,rfl⟩
    · apply Or.inr
      refine ⟨i-32,by omega,?_⟩
      change _ = plus (lenPtr a p) (i-32)
      rw [ptr,show 32+(i-32) = i by omega]

end Quic.ShellUDP.Bind
