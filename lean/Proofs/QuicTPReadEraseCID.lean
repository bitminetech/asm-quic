import Expected.QuicTPReadCID
import Proofs.QuicTPReadCIDAccess

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordPreserved wordWritten)

variable {p : Profile} {b : Buffers} {m u : Bytes} {n i d : Nat}

def cleared (p : Profile) (b : Buffers) (m : Bytes) (n : Nat) : Prop :=
  ∀ i < n, wordAt m (cell p b (stageOffset p - 64 + 8*i)) = 0

theorem cleared.start (p : Profile) (b : Buffers) (m : Bytes) : cleared p b m 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem cleared.next (g : Geometry p b) (h : cleared p b m n)
    (small : n < 4) (off : d = stageOffset p - 64 + 8*n)
    (store : u = written m (cell p b d) 0) :
    cleared p b u (n+1) ∧
    wordAt u (cell p b (resultOffset p)) = wordAt m (cell p b (resultOffset p)) ∧
    wordAt u (cell p b 24) = wordAt m (cell p b 24) := by
  have bounds : 96 ≤ stageOffset p ∧ stageOffset p ≤ frame p ∧
      stageOffset p ≤ resultOffset p + 16 ∧ resultOffset p + 8 ≤ frame p := by cases p <;> decide
  have pos := g.cellPos (d := d) (by omega)
  rw [store]
  refine ⟨?_,?_,?_⟩
  · intro j hj
    by_cases eq : j = n
    · rw [eq,← off,wordWritten]
    have first := g.cellPos (d := stageOffset p - 64 + 8*j) (by omega)
    rw [wordPreserved _ _ _ _ (.inr (by omega))]
    exact h _ (by omega)
  · have result := g.cellPos (d := resultOffset p) (by omega)
    exact wordPreserved _ _ _ _ (.inl (by omega))
  · have below := g.cellPos (d := 24) (by omega)
    exact wordPreserved _ _ _ _ (.inr (by omega))

def cidCharge {α : Type} (rest : α → Nat) : Sum CIDTrace α → Nat
  | .inl es => es.length
  | .inr trace => rest trace

end Quic.TPRead.Registered
