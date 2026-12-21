import Proofs.QuicOnAckMaximum
import Proofs.QuicOnAckScope

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside Access)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordPreserved subinside)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {xs ys : List (Nat × Address)}
    {i : Nat} {v w : Address}

theorem Installed.select (h : Installed p b m t xs) (subset : ∀ e ∈ ys, e ∈ xs) :
    Installed p b m t ys :=
  ⟨h.outside,fun _ _ e => h.value _ _ (subset _ e),fun _ _ e => h.aligned _ _ (subset _ e)⟩

theorem Installed.change (h : Installed p b m t xs) (g : Geometry p b)
    (fit : i+8 ≤ frame p) (al : i%8 = 0)
    (keep : ∀ d y, (d,y) ∈ ys → (d = i ∧ y = w) ∨
      ((d,y) ∈ xs ∧ (d+8 ≤ i ∨ i+8 ≤ d)))
    (store : u = written t (cell p b i) w) : Installed p b m u ys := by
  have prev : Installed p b m t [] := h.select (by simp)
  have singleton := prev.push g fit al (by simp) store
  refine ⟨singleton.outside,?_,?_⟩
  · intro d y hy
    rcases keep d y hy with ⟨rfl,rfl⟩|⟨mem,apart⟩
    · exact singleton.value _ _ List.mem_cons_self
    have loc := (h.aligned d y mem).2.1
    have pos := (singleton.aligned i w List.mem_cons_self).2.1
    rw [store,wordPreserved _ _ _ _ (by omega),h.value _ _ mem]
  · intro d y hy
    rcases keep d y hy with ⟨rfl,rfl⟩|⟨mem,_⟩
    · exact singleton.aligned _ _ List.mem_cons_self
    exact h.aligned _ _ mem

theorem pairAccess {x y : Access × Address × Nat} (hx : Allowed p b x) (hy : Allowed p b y) :
    ∀ op ∈ [x,y], Allowed p b op := by
  intro op mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> assumption

def saveLargest (b : Buffers) (m : Bytes) (k : SpaceID) :=
  written m (k.ptr b+16) (largest b m)

end Quic.OnAck.Registered
