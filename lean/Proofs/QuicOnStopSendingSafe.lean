import Proofs.QuicOnStopSendingRoom
import Proofs.QuicOnStopSendingBridge

namespace Quic.OnStopSending.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)

variable {p : Profile} {b : Buffers} {m n : Bytes} {v : Address}

theorem Geometry.dropKeeps (g : Geometry p b)
    (state : ¬ b.arena.Contains v) (stack : ¬ (b.peer.scratch p).Contains v) :
    StreamDrop.Registered.untouched p (b.drop p) v :=
  ⟨state,fun h => stack (submem g.dropWrite.1 h),fun h => stack (submem g.dropWrite.2 h)⟩

theorem Geometry.dropWrites (g : Geometry p b)
    (h : ¬ StreamDrop.Registered.untouched p (b.drop p) v) :
    Writable p b v := by
  by_cases st : b.arena.Contains v
  · exact .inr (.inl st)
  by_cases hit : (b.peer.scratch p).Contains v
  · exact .inr (.inr (submem g.innerScratch hit))
  exact False.elim (h (g.dropKeeps st hit))

def Kept (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v, StreamDrop.Registered.untouched p (b.drop p) v → n v.toNat = m v.toNat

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

end Quic.OnStopSending.Registered
