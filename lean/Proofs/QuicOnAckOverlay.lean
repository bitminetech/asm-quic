import Proofs.QuicOnAckFrameSupply
import Proofs.QuicRecordGoneOwnership
import Proofs.QuicRecordGoneRecords

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.Put24.Contract (Profile)

def overlay (b : Buffers) (m t : Bytes) : Bytes := fun j =>
  if b.arena.toNat ≤ j ∧ j < b.arena.toNat + b.extent then t j else m j

def Changed (p : Profile) (b : Buffers) (n : Nat) (s t : Bytes) :=
  ∀ v : Address, ¬ b.state.Contains v → ¬ (borrowed p b n).Contains v → t v.toNat = s v.toNat

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
  {n : Nat} {v : Address}

theorem overlayArena (b : Buffers) (m t : Bytes) :
    RecordGone.Same b.extent (arenaBytes b (overlay b m t)) (arenaBytes b t) := by
  intro i hi
  simp only [arenaBytes,overlay,if_pos (show b.arena.toNat ≤ b.arena.toNat+i ∧
    b.arena.toNat+i < b.arena.toNat+b.extent by omega)]

theorem overlayOutside (m t : Bytes) (away : ¬ b.state.Contains v) :
    overlay b m t v.toNat = m v.toNat := if_neg away

theorem Installed.child (bank : Installed p b m t slots) (g : Geometry p b) (loan : Loan p b n)
    (changed : Changed p b n t u) : Installed p b (overlay b m u) u slots := by
  refine ⟨?_,?_,bank.aligned⟩
  · intro a out
    by_cases hit : b.state.Contains a
    · exact (if_pos hit).symm
    rw [overlayOutside m u hit,changed a hit (fun h => out (loan.mem h)),bank.outside a out]
  intro d w pair
  obtain ⟨span,addr,_⟩ := bank.aligned d w pair
  refine Eq.trans ?_ (bank.value d w pair)
  apply sameWord (subvalid g.scratch span) (show inside ⟨cell p b d,8⟩ (cell p b d) 8 from
    ⟨Nat.le_refl _,Nat.le_refl _⟩)
  intro a hit
  apply changed
  · exact fun x => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) a x
      (submem (Geometry.scratchStack _ _) (submem span hit))
  intro bad
  have lower : (cell p b d).toNat ≤ a.toNat := hit.1
  have upper : a.toNat < (borrowed p b n).base.toNat + (n+p.stack) := bad.2
  have := loan.limit
  omega

theorem Installed.dropGone (bank : Installed p b m t (goneSlots p b v slots)) :
    Installed p b m t slots :=
  ⟨bank.outside,fun _ _ h => bank.value _ _ (.tail _ (.tail _ (.tail _ h))),
    fun _ _ h => bank.aligned _ _ (.tail _ (.tail _ (.tail _ h)))⟩

def Retired (b : Buffers) (off : Nat) (m t : Bytes) :=
  ∃ initial arg, RecordGone.Same b.extent initial (arenaBytes b m) ∧
    RecordGone.request arg = ⟨b.conn,off,true⟩ ∧
    RecordGone.Result b.extent initial arg (arenaBytes b t)

theorem Installed.retired (bank : Installed p b m t (goneSlots p b v slots)) (g : Geometry p b)
    (result : RecordGone.Result b.extent (arenaBytes b t)
      (RecordGone.Registered.requestBytes t (goneBuffers p b)) (arenaBytes b u)) :
    Retired b v.toNat m (overlay b m u) := by
  obtain ⟨freed,prev,own⟩ := result
  have view := overlayArena b m u
  exact ⟨_,_,bank.relative g,(bank.request g).1,freed,
    RecordGone.Registered.progress_transport prev view,
    RecordGone.Registered.Released.move own view⟩

end Quic.OnAck.Registered
