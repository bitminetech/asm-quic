import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellRoomSource
import Proofs.QuicStreamTellCosts

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

variable {b : Buffers} {p : Profile} {m : Bytes} {count n : Nat} {q : Request} {s : State}

theorem RoomSource.ready (source : RoomSource b m q s) (al : s.count % 8 = 0)
    (fits : n ≤ room q s) (min : 16 ≤ n) (mult : n % 8 = 0) : ListReady b m s.count n := by
  have ext := source.extent
  unfold room Room.available at fits
  exact ⟨by omega,al,min,mult,source.size,source.offset,source.count⟩

theorem ListReady.record (data : ListReady b m count n) (g : Geometry p b) :
    inside b.list (actionRecord b count) n ∧ (actionRecord b count).toNat % 8 = 0 := by
  have pos : 0 < n := by have := data.width;omega
  have eq : (actionRecord b count).toNat = b.actions.toNat + (24+count) :=
    offset_nat g.list data.enough pos
  exact ⟨inside_offset g.list data.enough pos,by
    rw [eq]
    have := g.aligned b.actions (by simp)
    have := data.aligned
    omega⟩

def handleFields (b : Buffers) (m : Bytes) (q : Request) (count : Nat) :=
  openedHandles (posted b m 6 count 40) (actionRecord b count) q

theorem nestedSteps {α : Type} {k : Callee} {e : α} {es : List Event} :
    Observation.nested k e ∉ es.map Observation.step := by
  intro h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp h
  cases eq

theorem nestedInject {α β : Type} {k : Callee} {e : β} {es : List (Observation α)} {f : α → β}
    (h : Observation.nested k e ∈ injectLog f es) : ∃ log, Observation.nested k log ∈ es := by
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
  cases x with
  | step => cases eq
  | nested _ log => cases eq;exact ⟨log,hx⟩

end Quic.StreamTell.Registered
