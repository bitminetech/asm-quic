import Proofs.QuicOnResetStreamRoom
import Proofs.QuicOnResetStreamBridge

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)

variable {p : Profile} {b : Buffers} {m n : Bytes} {v : Address}

theorem Geometry.dropKeeps (g : Geometry p b)
    (state : ¬ b.arena.Contains v) (stack : ¬ (b.peer.scratch p).Contains v) :
    (¬ b.arena.Contains v ∧ ¬ ((b.drop p).stackWrite p).Contains v) :=
  ⟨state,fun h => stack (submem g.dropWrite h)⟩

theorem Geometry.dropWrites (g : Geometry p b)
    (h : b.arena.Contains v ∨ ((b.drop p).stackWrite p).Contains v) :
    Writable p b v := by
  by_cases st : b.arena.Contains v
  · exact .inr (.inl st)
  by_cases hit : (b.peer.scratch p).Contains v
  · exact .inr (.inr (submem g.innerScratch hit))
  exact False.elim (h.elim st (g.dropKeeps st hit).2)

def Kept (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v, (¬ b.arena.Contains v ∧ ¬ ((b.drop p).stackWrite p).Contains v) → n v.toNat = m v.toNat

theorem Kept.after (h : Kept p b m n) (g : Geometry p b) : AfterCall p b m n :=
  fun v hit => h v (g.dropKeeps hit.2.1 hit.2.2)

theorem Kept.answer (h : Kept p b m n) (g : Geometry p b) (hit : inside b.answer v 8) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) (Quic.StreamFree.Registered.subvalid g.answer hit) (w := 1) hi (by decide)
  rw [← pos]
  have cell := offset_in g.answer hit hi
  apply h
  apply g.dropKeeps
  · exact fun st => g.stateApart List.mem_cons_self _ st cell
  · exact fun st => g.answerApart List.mem_cons_self _ cell
      (submem (Geometry.scratchStack p b) (submem g.innerScratch st))

end Quic.OnResetStream.Registered
