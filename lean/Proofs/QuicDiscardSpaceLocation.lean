import Proofs.QuicDiscardSpaceEdges

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}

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

theorem Bound.terminal (h : Bound d p) {read} (caller : callerBinding l p read)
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
    obtain ⟨site,mem,linkEq,_⟩ := caller.2
    rw [ret,continuation,l.callIdentity,linkEq,h.dest,h.base,l.entryIdentity,h.entry] at eq
    have bad : site.2.site + BitVec.ofNat 64 pr.callLength ≠
        (linkMap pr).entry + BitVec.ofNat 64 (k.target pr) := by
      have check (pr : Profile) (k : Site) : (linkMap pr).incoming.all (fun q =>
          decide (q.2.site + BitVec.ofNat 64 pr.callLength ≠
            (linkMap pr).entry + BitVec.ofNat 64 (k.target pr))) = true := by
        cases pr <;> cases k <;> decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp (check pr k) site mem)
    exact bad (by bv_omega)

end Quic.DiscardSpace.Registered
