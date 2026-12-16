import Expected.QuicStreamAckedRaw
import Proofs.QuicStreamAckedEdges

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamLost.Linked (sites childPC text entry)
open Quic.StreamLoss.Registered (frameSize stackLimit Holds)
open Quic.RangesAdd (Interval)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {s : Nat} {m orig : Bytes} {r : Interval}

variable {S : Type} {step : S → S → Prop} {x y z : S}

theorem Path.append (a : Path step x y) (b : Path step y z) : Path step x z := by
  induction a with
  | refl => exact b
  | next one _ ih => exact .next one (ih b)

theorem Path.single (a : step x y) : Path step x y := .next a (.refl _)

theorem Path.unique (det : ∀ x y z, step x y → step x z → y = z)
    (a : Path step x y) (b : Path step x z)
    (endY : ∀ u, ¬ step y u) (endZ : ∀ u, ¬ step z u) : y = z := by
  induction a generalizing z with
  | refl =>
    cases b with
    | refl => rfl
    | next one => exact False.elim (endY _ one)
  | next one rest ih =>
    cases b with
    | refl => exact False.elim (endZ _ one)
    | next other tail =>
      cases det _ _ _ one other
      exact ih tail endY endZ

private theorem outside (base : Address) (off size : Nat)
    (lo : size ≤ off) (hi : off < 2^64) :
    ¬ (Region.mk base size).Contains (base + BitVec.ofNat 64 off) := by
  simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  omega

theorem Bound.notWrapper (h : Bound d p) (k : Site) :
    ¬ (p.code pr).Contains (d.load k).actualEntry := by
  rw [h.dest]
  apply outside
  · cases pr <;> cases k <;> decide +kernel
  · cases pr <;> cases k <;> decide

theorem Bound.distinct (h : Bound d p) {i j : Site}
    (eq : continuation (d.load i) = continuation (d.load j)) : i = j := by
  rw [h.ret,h.ret] at eq
  have same : BitVec.ofNat 64 (i.resume pr) = BitVec.ofNat 64 (j.resume pr) := by bv_omega
  have rule (pr : Profile) (i j : Site) :
      BitVec.ofNat 64 (i.resume pr) = BitVec.ofNat 64 (j.resume pr) → i = j := by
    cases pr <;> cases i <;> cases j <;> decide
  exact rule pr i j same

theorem Bound.location (h : Bound d p) {pc link : Option Address} {i j : Option Site}
    (a : Location p d pc link i) (b : Location p d pc link j) : i = j := by
  cases i <;> cases j
  · rfl
  · obtain ⟨v,hv,hit⟩ := a
    rw [Option.some.inj (hv.symm.trans b.1)] at hit
    exact False.elim (h.notWrapper _ hit)
  · obtain ⟨v,hv,hit⟩ := b
    rw [Option.some.inj (hv.symm.trans a.1)] at hit
    exact False.elim (h.notWrapper _ hit)
  · exact congrArg some (h.distinct (Option.some.inj (a.2.symm.trans b.2)))

theorem Bound.terminal (h : Bound d p) (caller : l.linkedCall = (linkMap pr).caller.site)
    (ret : p.ret = continuation l) (no : ¬ (p.code pr).Contains p.ret)
    {link : Option Address} (i : Option Site) : ¬ Location p d (some p.ret) link i := by
  intro loc
  cases i with
  | none =>
    obtain ⟨v,hv,hit⟩ := loc
    rw [Option.some.inj hv] at no
    exact no hit
  | some k =>
    have eq := Option.some.inj loc.1
    rw [ret,continuation,l.callIdentity,caller,h.dest,h.base,l.entryIdentity,h.entry] at eq
    have bad : (linkMap pr).caller.site + BitVec.ofNat 64 pr.callLength ≠
        (linkMap pr).entry + BitVec.ofNat 64 (k.target pr) := by
      cases pr <;> cases k <;> decide +kernel
    exact bad (by bv_omega)

end Quic.StreamAcked.Registered
