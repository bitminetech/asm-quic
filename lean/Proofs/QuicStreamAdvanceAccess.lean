import Proofs.QuicStreamAdvanceRelocation

namespace Quic.StreamAdvance.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Access Event inside)
open Quic.RangesRemove.Registered (within permitted Data)

variable {p : Buffers} {profile : Profile} {s : Nat} {q : RangesRemove.Registered.Public}

theorem boundWithin {r : Region} {v : Address} {w : Nat}
    (small : r.size ≤ 104) (pos : 0 < w) (hit : within r v w) : inside r v w := by
  have beginAt : r.Contains v := by simpa using hit 0 pos
  have lo := beginAt.1
  have top : v.toNat + w ≤ 2^64 := by
    apply Classical.byContradiction
    intro over
    have lt := v.isLt
    have h := hit (2^64 - v.toNat) (by omega)
    have j := hit (2^64 - 1 - v.toNat) (by omega)
    have zero := h.1
    have hi := j.2
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at zero hi
    omega
  refine ⟨lo,?_⟩
  have last := (hit (w-1) (by omega)).2
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : w-1 < 2^64),
    Nat.mod_eq_of_lt (by omega)] at last
  omega

def accessList : Option Data → List (Access × Address × Nat)
  | none => []
  | some (.read v w) => [(.read,v,w)]
  | some (.write v w) => [(.write,v,w)]

def positive : Option Data → Prop
  | none => True
  | some (.read _ w) | some (.write _ w) => 0 < w

theorem permittedAccess {stack : Bool} {data : Option Data} {pc : Address} {width : Nat}
    (g : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    (state : q.state = listPtr p s) (cap : q.capacity = 6)
    (request : inside (p.stackRead profile) q.indexPtr 16)
    (ret : stack = true → inside (p.stackRead profile) q.sp 8)
    (fetch : inside (p.removal profile) pc width)
    (nonzero : positive data) (allowed : permitted q stack data) :
    eventAllowed profile p ⟨pc,width,accessList data⟩ := by
  have here {v : Address} {w : Nat} (nz : 0 < w)
      (h : within ⟨q.state, RangesRemove.listSize q.capacity⟩ v w) : inside p.stateRegion v w := by
    rw [state,cap] at h
    have bound := boundWithin (by dsimp; decide) nz h
    have sub := list_inside g fit
    exact ⟨Nat.le_trans sub.1 bound.1,Nat.le_trans bound.2 sub.2⟩
  refine ⟨Or.inr (Or.inr fetch),?_⟩
  cases data with
  | none => simp [accessList]
  | some op =>
    cases op with
    | read v w =>
      intro op mem
      obtain rfl := List.mem_singleton.mp mem
      rcases allowed with h | arg | ⟨x,sp⟩
      · exact Or.inl (here nonzero h)
      · have bound := boundWithin (by dsimp; decide) nonzero arg
        exact Or.inr (Or.inr ⟨Nat.le_trans request.1 bound.1,Nat.le_trans bound.2 request.2⟩)
      · have bound := boundWithin (by dsimp; decide) nonzero sp
        exact Or.inr (Or.inr ⟨Nat.le_trans (ret x).1 bound.1,Nat.le_trans bound.2 (ret x).2⟩)
    | write v w =>
      intro op mem
      obtain rfl := List.mem_singleton.mp mem
      exact Or.inl (here nonzero allowed)

end Quic.StreamAdvance.Registered
