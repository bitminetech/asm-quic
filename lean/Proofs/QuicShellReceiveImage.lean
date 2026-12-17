import Proofs.QuicShellReceiveRegions

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.ShellSockaddr (OS Within nativeLength nativeFamily)
open Quic.ShellReceive (Datagram)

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

def nativeByte (os : OS) (d : Datagram) (i : Nat) :=
  if i = 0 then BitVec.ofNat 8 (if os = .macos then nativeLength d.family else nativeFamily os d.family)
  else if i = 1 then BitVec.ofNat 8 (if os = .macos then nativeFamily os d.family else 0)
  else d.source i

structure Locations (a : Profile) (p : Key) (off : Nat) (map : Address → Address) : Prop where
  src : ∀ i < 32, ∀ j < 32,
    map (plus (buffers a p off).input i) = map (plus (buffers a p off).input j) → i = j
  data : ∀ i < 2048, ∀ j < 2048,
    map (plus (plus p.list off+64) i) = map (plus (plus p.list off+64) j) → i = j
  apart : ∀ i < 32, ∀ j < 2048,
    map (plus (buffers a p off).input i) ≠ map (plus (plus p.list off+64) j)

theorem plusInj (base : Address) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (eq : plus base i = plus base j) : i = j := by
  have same := congrArg (fun x => (x-base).toNat) eq
  simp only [plus,BitVec.add_comm base,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at same
  exact same

theorem locations (g : Geometry .receive a p) (room : off+2112 ≤ p.extent) :
    Locations a p off id := by
  refine ⟨fun i hi j hj => plusInj _ (by omega) (by omega),
    fun i hi j hj => plusInj _ (by omega) (by omega),?_⟩
  intro i hi j hj eq
  simp only [id] at eq
  have stack := withinRegion g.stackValid (sourceRoom g off)
    (x := plus (buffers a p off).input i) ⟨i,hi,rfl⟩
  have part := withinRegion g.part (dataRoom g room)
    (x := plus (plus p.list off+64) j) ⟨j,hj,rfl⟩
  exact (g.listApart _ part).1 (.inl (eq ▸ stack))

theorem Writer.supply (m : Writer S) (s : S) {map : Address → Address}
    (loc : Locations a p off map) (d : Datagram) :
    ∃ u, m.frame s u ∧
      (∀ i < 32, m.get u (map (plus (buffers a p off).input i)).toNat =
        some (nativeByte (platform a) d i)) ∧
      (∀ i (hi : i < d.payload.length), m.get u (map (plus (plus p.list off+64) i)).toNat =
        some d.payload[i]) ∧
      ∀ k, (∀ x, osWrites a p off x → k ≠ (map x).toNat) → m.get u k = m.get s k := by
  obtain ⟨t,ok,src,away⟩ := m.fill s s (m.refl _) _ (nativeByte (platform a) d) 32 loc.src
  obtain ⟨u,fr,data,rest⟩ := m.fill s t ok _ (fun i => d.payload[i]?.getD 0) 2048 loc.data
  refine ⟨u,fr,?_,?_,?_⟩
  · intro i hi
    rw [rest _ (fun j hj eq => loc.apart i hi j hj (BitVec.eq_of_toNat_eq eq))]
    exact src _ hi
  · intro i hi
    rw [data i (Nat.lt_of_lt_of_le hi d.fits),List.getElem?_eq_getElem hi]
    rfl
  · intro k out
    rw [rest _ (fun i hi => out _ (.inl ⟨i,hi,rfl⟩))]
    exact away k (fun i hi => out _ (.inr (.inl ⟨i,hi,rfl⟩)))

end Quic.ShellUDP.Receive
