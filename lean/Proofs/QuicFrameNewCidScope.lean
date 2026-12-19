import Proofs.QuicFrameNewCidCopy

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside Access)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.Registered (inside_offset)

variable {p : Profile} {b : Buffers} {v : Address} {w : Nat}

def Allowed (p : Profile) (b : Buffers) : Access × Address × Nat → Prop
  | (.read, a, n) => inside b.arena a n ∨ inside b.input a n ∨ inside b.source a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.arena a n ∨ inside b.answer a n ∨ inside (b.scratch p) a n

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


theorem Geometry.slot_span (g : Geometry p b) (d w : Nat) (bound : d + w ≤ 2520)
    (pos : 0 < w) : inside b.arena (slotBase b + BitVec.ofNat 64 d) w :=
  StreamFree.Registered.subinside g.slot_inside
    (inside_offset (d := d) (StreamFree.Registered.subvalid g.arena g.slot_inside) bound pos)

structure Safe (p : Profile) (b : Buffers) (n : Nat) (es : List Event) : Prop where
  scope : Scoped p b es
  steps : es.length ≤ n

variable {es fs : List Event} {m n : Nat}

theorem Safe.append (h : Safe p b m es) (k : Safe p b n fs) : Safe p b (m+n) (es ++ fs) :=
  ⟨h.scope.append k.scope, by rw [List.length_append]; exact Nat.add_le_add h.steps k.steps⟩

theorem Safe.mono (h : Safe p b m es) (bound : m ≤ n) : Safe p b n es :=
  ⟨h.scope, Nat.le_trans h.steps bound⟩

theorem Safe.nil : Safe p b n [] := ⟨Scoped.empty, Nat.zero_le _⟩

end Quic.FrameNewCid.Registered
