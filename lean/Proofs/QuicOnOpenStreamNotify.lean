import Proofs.QuicOnOpenStreamIDMemory

namespace Quic.OnOpenStream.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m n : Bytes} {x : Input} {u v : Address}

def Notice (p : Profile) (b : Buffers) (m : Bytes) :=
  wordAt m (b.appendArg p) = 6 ∧ wordAt m (b.appendArg p + 8) = 40

theorem notice (a : u = b.appendArg p) (d : v = b.appendArg p + 8)
    (pos : v.toNat = u.toNat + 8)
    (eq : n = written (written m u 6) v 40) :
    Notice p b n := by
  rw [Notice,← d,← a,eq,wordWritten,wordPreserved _ _ _ _ (by omega),wordWritten]
  exact ⟨rfl,rfl⟩

end Quic.OnOpenStream.Registered
