import Proofs.QuicStreamFrameReaderPublic
import Proofs.QuicStreamFrameRoom
import Proofs.QuicStreamFrameGuards

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

inductive Decision (b : Buffers) where
  | denied
  | badOffset
  | noData
  | headerShort (fit : representable b.q)
  | dataShort (fit : representable b.q)
  | tested (fit : representable b.q) (es : ReaderLog) (status : Address)

def choose (b : Buffers) (m : Bytes) (es : ReaderLog) : Decision b :=
  if admitted b.q then
    if fit : representable b.q then
      if empty b.q then .noData
      else if b.q.room < overhead b.q fit then .headerShort fit
      else if b.q.room < minimum b.q fit then .dataShort fit
      else .tested fit es (readerAnswer b fit m).status.toBitVec
    else .badOffset
  else .denied

def Informed {p : Profile} (model : StreamRead.Model p) (b : Buffers) (m : Bytes)
    (pub : Nat → Prop) (es : ReaderLog) :=
  ∀ fit : representable b.q, reachesReader b.q fit → ReaderReport model b fit m pub es

variable {b : Buffers} {p : Profile} {m t : Bytes} {pub pub' : Nat → Prop}
  {es fs : ReaderLog} {model : StreamRead.Model p}

theorem reachActive {fit : representable b.q} (h : reachesReader b.q fit) :
    ¬empty b.q ∧ minimum b.q fit ≤ b.q.room := by
  obtain ⟨_,active,room,more⟩ := h
  unfold empty minimum
  constructor
  · rintro ⟨zero,off⟩
    simp [zero,off] at active
  · split <;> omega

theorem activeReach (allowed : admitted b.q = true) (fit : representable b.q)
    (data : ¬empty b.q) (room : minimum b.q fit ≤ b.q.room) : reachesReader b.q fit := by
  refine ⟨allowed,?_,?_⟩
  · by_cases zero : b.q.count = 0
    · cases off : b.q.fin
      · exact (data ⟨zero,off⟩).elim
      · exact .inr rfl
    · exact .inl zero
  · unfold minimum at room
    split at room <;> omega

theorem Informed.paired (verified : Equal (StreamRead.requirements model))
    (left : Informed model b m pub es) (right : Informed model b t pub' fs)
    (agree : HeaderAgreement b m t pub) :
    choose b m es = choose b t fs ∧ SameOutput b.q (answer b m) (answer b t) := by
  unfold choose
  by_cases allowed : admitted b.q = true
  case neg =>
    have denied := Bool.eq_false_iff.mpr allowed
    rw [if_neg allowed,if_neg allowed,blockedAnswer m denied,blockedAnswer t denied]
    exact ⟨rfl,.deferred⟩
  rw [if_pos allowed,if_pos allowed]
  by_cases fit : representable b.q
  case neg =>
    rw [dif_neg fit,dif_neg fit,badOffsetAnswer m allowed fit,badOffsetAnswer t allowed fit]
    exact ⟨rfl,.invalid⟩
  rw [dif_pos fit,dif_pos fit]
  by_cases data : empty b.q
  · rw [if_pos data,if_pos data,emptyAnswer m allowed fit data,emptyAnswer t allowed fit data]
    exact ⟨rfl,.deferred⟩
  rw [if_neg data,if_neg data]
  by_cases small : b.q.room < minimum b.q fit
  · rw [if_pos small,if_pos small,smallAnswer m allowed fit data small,smallAnswer t allowed fit data small]
    exact ⟨rfl,.tooSmall⟩
  have reach := activeReach allowed fit data (Nat.le_of_not_lt small)
  obtain ⟨logs,status,same⟩ := ReaderReport.paired verified (left fit reach) (right fit reach) agree reach
  rw [logs,status]
  exact ⟨rfl,same⟩

theorem budgetReader (p : Profile) (b : Buffers) (fit : representable b.q) :
    290 + StreamRead.workBound (readerKey p b fit) + 170 ≤ 24*b.q.arena + 8*b.q.count + 600 := by
  change 290 + (64 + 24*b.q.arena + 8*min b.q.count (b.q.room - overhead b.q fit)) + 170 ≤ _
  omega

end Quic.StreamFrame.Registered
