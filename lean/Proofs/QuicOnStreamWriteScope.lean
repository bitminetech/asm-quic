import Proofs.QuicOnStreamWritePreserved
import Proofs.QuicLookupBaseline

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside Access)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.Registered (inside_offset)

variable {p : Profile} {b : Buffers} {v : Address} {w : Nat}

def Allowed (p : Profile) (b : Buffers) : Access × Address × Nat → Prop
  | (.read, a, n) => inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.arena a n ∨ inside (b.scratch p) a n

def Scoped (p : Profile) (b : Buffers) (es : List Event) :=
  ∀ e ∈ es, permitted p b e

theorem Scoped.cons {e : Event} {es : List Event} (ok : permitted p b e) (rest : Scoped p b es) :
    Scoped p b (e::es) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h
  · exact ok
  · exact rest _ h

theorem Scoped.empty : Scoped p b [] := by intro e he; cases he

theorem Scoped.append {es fs : List Event} (a : Scoped p b es) (c : Scoped p b fs) :
    Scoped p b (es ++ fs) := by
  intro e h
  exact (List.mem_append.mp h).elim (a e) (c e)

theorem Geometry.observed (g : Geometry p b) {d : Nat} {xs : List (Access × Address × Nat)}
    (fit : d+w ≤ (b.code p).size) (pos : 0 < w) (scope : ∀ op ∈ xs, Allowed p b op) :
    permitted p b ⟨b.entry + BitVec.ofNat 64 d,w,xs⟩ := by
  refine ⟨inside_offset g.code fit pos,?_⟩
  rintro ⟨op,v,n⟩ h
  cases op <;> exact scope _ h

theorem noAccess : ∀ op ∈ ([] : List (Access × Address × Nat)), Allowed p b op := by simp

theorem singleAccess {x : Access × Address × Nat} (h : Allowed p b x) :
    ∀ op ∈ [x], Allowed p b op := by simpa

theorem load_unique {l m : Load p} (entry : l.linkedEntry = m.linkedEntry)
    (site : l.linkedCall = m.linkedCall) (actual : l.actualEntry = m.actualEntry) :
    l = m := by
  have slide : l.slide = m.slide := by
    rw [l.entryIdentity,m.entryIdentity,entry] at actual
    bv_omega
  have call : l.actualCall = m.actualCall := by
    rw [l.callIdentity,m.callIdentity,site,slide]
  have disp : l.displacement = m.displacement := by
    have h := l.linkedTarget
    rw [site,entry] at h
    have := m.linkedTarget
    bv_omega
  cases l; cases m
  dsimp only at *
  subst_vars
  rfl

theorem lookup_public {d f : Lookup.Data p .stream} {x y : Input}
    (b : d.b = f.b) (a : Slot.Registered.Agrees (lookupValues x) d.v)
    (c : Slot.Registered.Agrees (lookupValues y) f.v) (pub : Slot.Registered.Agrees (lookupValues x) (lookupValues y)) :
    Lookup.Public d f := by
  refine ⟨b,?_,Lookup.chain (Lookup.reverse a) (Lookup.chain pub c)⟩
  exact load_unique (d.callee.trans f.callee.symm) (d.nested.trans f.nested.symm)
    (by rw [d.target,f.target,b])

end Quic.OnStreamWrite.Registered
