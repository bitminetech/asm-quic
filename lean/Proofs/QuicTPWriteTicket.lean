import Proofs.QuicTPWriteLoan
import Proofs.QuicTPWriteCodec

namespace Quic.TPWrite.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (submem subvalid)
open Quic.TPInt.Registered (ranges)

variable {p : Profile} {b : Buffers}

theorem apartBytes {r q : Region} (v : r.Valid) (u : q.Valid) (apart : r.Disjoint q) :
    ∀ i < r.size, ∀ j < q.size,
      r.base + BitVec.ofNat 64 i ≠ q.base + BitVec.ofNat 64 j := by
  intro i hi j hj e
  have x := offset_in v (a := r.base) (w := r.size) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  rw [e] at x
  exact apart _ x (offset_in u ⟨Nat.le_refl _,Nat.le_refl _⟩ hj)

structure Ticket {q : TPInt.Linked.Profile} (l : Load p) (d : Calls p) (b : Buffers)
    (k : Fin 6) (body width writer : List UInt8) (read : Address → BitVec 8)
    (exec : Address → Prop) (load : TPInt.Registered.Load q) : Prop where
  base : load.base = b.child .integer
  slide : load.slide = l.slide
  site : load.edge.site = (d k).linkedCall
  target : load.ret = continuation (d k)
  rights : TPInt.Registered.Geometry load (loan p b exec) (b.childSP p)
    (field p b 0) (field p b 8) (field p b 16) (field p b 32) body width writer
  text : TPInt.Registered.Binding load body width writer read exec

theorem ticket {l : Load p} {d : Calls p} (g : Geometry p b)
    (bound : Bound l d b) (rel : Relocation l) (k : Fin 6)
    {body width writer : List UInt8} {read prior : Address → BitVec 8}
    {exec : Address → Prop}
    (mapped : ∀ c : TPInt.Registered.Load (target p), c.slide = l.slide →
      ∀ pair ∈ ranges c body width writer,
        let r : Region := ⟨pair.1,pair.2.length⟩
        r.Disjoint (b.scratch p) ∧ TPInt.Registered.Loaded prior exec pair.1 pair.2 ∧
        ∀ v, r.Contains v → ¬ Writable p b v)
    (stable : ∀ v, ¬ Writable p b v → read v = prior v)
    {q} (same : target p = q) :
    ∃ c : TPInt.Registered.Load q, Ticket l d b k body width writer read exec c := by
  subst q
  let c := integerLoad l rel k
  have text := mapped c rfl
  refine ⟨c,bound.child rel k,rfl,?_,bound.resume rel k,g.rights c exec
    (fun pair h => (text pair h).1),?_⟩
  · exact (edgeFacts p k).1.trans (bound.links k).2.1.symm
  · intro pair hp
    obtain ⟨_,⟨valid,bytes⟩,safe⟩ := text pair hp
    refine ⟨valid,?_⟩
    intro i hi
    have hit := offset_in valid (a := pair.1) (w := pair.2.length) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
    rw [stable _ (safe _ hit)]
    exact bytes i hi

theorem Geometry.workValid (g : Geometry p b) {i n : Nat}
    (fit : i+n ≤ 64) (pos : 0 < n) (al : i%8 = 0) :
    (Region.mk (field p b i) n).Valid := subvalid g.scratch (g.workFit fit pos al).1

theorem Geometry.workApart (g : Geometry p b) {i : Nat} (fit : i+8 ≤ 32) (al : i%8 = 0) :
    (Region.mk (field p b i) 8).Disjoint ⟨field p b 32,32⟩ := by
  intro v h k
  simp only [Region.Contains] at h k
  rw [(g.workFit (i := i) (n := 8) (by omega) (by decide) al).2.1] at h
  rw [(g.workFit (i := 32) (n := 32) (by decide) (by decide) (by decide)).2.1] at k
  omega

theorem Geometry.stackBound (g : Geometry p b) :
    nestedFrame p ≤ (b.childSP p).toNat := by
  rw [g.child_nat,g.fp_nat]
  have := g.below
  unfold writable at *
  omega

theorem Geometry.shortStack (_g : Geometry p b) {n : Nat} (fit : n ≤ nestedFrame p + p.stack) :
    inside (b.scratch p) (b.stackBase p) n := by
  simp only [inside,Buffers.scratch,writable]
  omega

theorem Geometry.safeCode (g : Geometry p b) {r : Region} (valid : r.Valid)
    (apart : r.Disjoint (b.scratch p)) {v n} (fit : inside (b.scratch p) v n) :
    ∀ i < r.size, ∀ j < n, r.base + BitVec.ofNat 64 i ≠ v + BitVec.ofNat 64 j :=
  apartBytes valid (subvalid g.scratch fit) (fun _ a c => apart _ a (submem fit c))

end Quic.TPWrite.Registered
