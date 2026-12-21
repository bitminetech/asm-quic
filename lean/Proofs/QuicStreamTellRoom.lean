import Expected.QuicStreamTellRoomCall

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Room.Registered (Machine TraceEvent)

variable {p : Profile} {m : Machine p} {l : Load p} {s t : m.State} {es : List TraceEvent}

theorem roomSites (p : Profile) : ∀ i, (callSite (roomSite p i)).kind = .room := by
  cases p <;> decide +kernel

structure RoomResult (m : Machine p) (l : Load p) (s : m.State) (es : List TraceEvent)
    (t : m.State) : Prop where
  status : m.status t = some 0
  memory : m.memory t = m.store s (m.word s)
  abi : m.returned l s t
  scope : m.Access l s es
  bound : es.length ≤ 12

theorem RoomRun.finish (h : RoomRun m l s es t) (verified : Equal m.Requirements) :
    RoomResult m l s es t :=
  ⟨verified.referenceStatus l s es t h.entry h.ran,
    (verified.referenceOutput l s es t h.entry h.ran).1,
    verified.callingConvention.2 l s es t h.entry h.ran,
    verified.memoryBounds l s es t h.entry h.ran,
    verified.terminationAndBounds.2 l s es t h.entry h.ran⟩

theorem RoomRun.total (verified : Equal m.Requirements) (start : m.admitted l s) :
    ∃ es t, RoomRun m l s es t := by
  obtain ⟨es,t,run⟩ := verified.terminationAndBounds.1 l s start
  exact ⟨es,t,start,run⟩

theorem RoomRun.paired {s' t' : m.State} {es' : List TraceEvent}
    (left : RoomRun m l s es t) (right : RoomRun m l s' es' t')
    (verified : Equal m.Requirements) (same : m.publicKey l s = m.publicKey l s') :
    es = es' ∧ m.fetches l es = m.fetches l es' :=
  verified.publicControlAndAddresses l s s' es es' t t' left.entry right.entry
    left.ran right.ran same

theorem RoomResult.value (h : RoomResult m l s es t) {q : Request} {state : State}
    (size : (m.size s).toNat = q.extent) (count : (m.count s).toNat = state.count)
    (reserve : (m.reserve s).toNat = q.reserve) :
    m.memory t = m.store s (BitVec.ofNat 64 (room q state)) := by
  rw [h.memory,Machine.word,Room.word,size,count,reserve]
  rfl

end Quic.StreamTell.Registered
