import Proofs.QuicCheckEventBaseline
import Proofs.QuicLookupBounds

namespace Quic.CheckEvent
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte member)
open Quic.Put24.Contract (Profile)
open Quic.Slot.Registered (Obs)
variable {p : Profile} (d : Data p)
abbrev num (n : Nat) := BitVec.ofNat 64 n

def writable (a : Args) (v : Address) := a.result.Contains v ∨ a.frame.Contains v

theorem frameStack {a : Args} (p : Profile) {v : Address} (h : a.frame.Contains v) :
    (a.stack p).Contains v := by
  unfold Args.frame Region.Contains at h
  unfold Args.stack Region.Contains
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.le_add_right 16 p.stack) _)⟩

theorem textKept {r : Region} (which : r ∈ [d.a.code p,d.a.callee p,d.a.source p d.e])
    (v : Address) (h : r.Contains v) : ¬ writable d.a v := by
  have g := d.text _ which
  exact fun m => m.elim (g.2.1 v h) (fun f => g.2.2.1 v h (frameStack p f))

theorem inputKept {r : Region} (which : r ∈ [d.a.bytes,d.a.header])
    (v : Address) (h : r.Contains v) : ¬ writable d.a v := by
  have mem : r ∈ [d.a.bytes,d.a.header,d.a.stack p] := by
    simp at which ⊢
    exact which.imp_right Or.inl
  exact fun m => m.elim (d.disjoint r mem v h) (fun f => d.separated r which v h (frameStack p f))

theorem frameBase : (d.a.sp-16).toNat = d.a.sp.toNat-16 := by
  have := d.stack.1
  rw [BitVec.toNat_sub,show (16 : Address).toNat = 16 from rfl]
  omega

theorem frameValid : d.a.frame.Valid := by
  change (d.a.sp-16).toNat + 16 ≤ 2^64
  have := d.stack.1
  rw [frameBase d]
  omega

theorem fieldRead {i : Nat} (fits : i + 8 ≤ d.a.count) (off : i%8 = 0) :
    CanRead p d.a (atByte d.a.event i) 8 :=
  .inl ⟨rfl,.inr (.inr ⟨i,off,fits,rfl⟩)⟩

theorem fieldCell {i : Nat} (fits : i + 8 ≤ d.a.count) {j : Nat} (lt : j < 8) :
    ¬ writable d.a (atByte d.a.event i + num j) := by
  unfold atByte num
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact inputKept d (r := d.a.bytes) (by simp) _ (member d.event (i := i+j)
    (by change i+j < d.a.count;omega))

def ev (a : Args) (i : Nat) : Obs := (atByte a.entry i,none,none)
def load (a : Args) (i : Nat) (v : Address) (n : Nat) : Obs := (atByte a.entry i,some (v,n),none)
def save (a : Args) (i : Nat) (v : Address) (n : Nat) : Obs := (atByte a.entry i,none,some (v,n))

end Quic.CheckEvent
