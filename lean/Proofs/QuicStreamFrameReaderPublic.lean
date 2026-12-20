import Proofs.QuicStreamFrameReaderResult
import Proofs.QuicStreamFramePublic

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamRead (Chunk Reaches headerFits chunkFits slices metadata)

variable {p : Profile} {model : StreamRead.Model p} {b : Buffers} {fit : representable b.q}
    {m t : Bytes} {pub pub' : Nat → Prop} {es fs : ReaderLog}

private theorem visitedSlices {k : StreamRead.Public} {x y : Nat → Chunk}
    (agree : ∀ i n, Reaches k x i n → headerFits k.values.arenaExtent i → x i = y i)
    (link remaining : Nat) (reach : Reaches k x link remaining) :
    slices k.values.arenaExtent x link remaining = slices k.values.arenaExtent y link remaining := by
  induction remaining using Nat.strongRecOn generalizing link with
  | ind budget ih =>
    conv => lhs;rw [slices]
    conv => rhs;rw [slices]
    by_cases empty : link = 0
    · simp [empty]
    by_cases hdr : headerFits k.values.arenaExtent link
    · simp only [empty,if_false,if_pos hdr,← agree link budget reach hdr]
      by_cases ok : chunkFits k.values.arenaExtent link budget (x link)
      · have smaller : budget - (x link).length < budget := by
          have := ok.1
          have := ok.2.1
          omega
        rw [dif_pos ok,dif_pos ok,ih _ smaller _ (.next reach hdr ok)]
      · simp [ok]
    · simp [empty,hdr]

private theorem visitedStatus {k : StreamRead.Public} {x y : Nat → Chunk}
    (agree : StreamRead.destinationFits k.values → 0 < k.values.count →
      StreamRead.queueFits k.values k.queue →
      ∀ i n, Reaches k x i n → headerFits k.values.arenaExtent i → x i = y i)
    (left right : Nat → UInt8) :
    (StreamRead.reference k.values k.queue x left).status =
    (StreamRead.reference k.values k.queue y right).status := by
  unfold StreamRead.reference
  split
  · rfl
  split
  · rfl
  split
  · rfl
  have h := agree (by unfold StreamRead.destinationFits;omega) (by omega)
    (by unfold StreamRead.queueFits;omega)
  rw [visitedSlices h _ _ .head]
  split <;> rfl

theorem ReaderReport.status (verified : Equal (StreamRead.requirements model))
    (h : ReaderReport model b fit m pub es) (agree : HeaderAgreement b m t pub) :
    (readerAnswer b fit m).status = (readerAnswer b fit t).status := by
  obtain ⟨d,s,final,entry,run,key,vis,left⟩ := h
  have loan : StreamRead.Provenance (model.key d s) (model.word s) (model.publicHeader s)
      (model.payloadLoan s) := (verified.permittedDisclosure d s es final entry run).1
  rw [key,vis] at loan
  have back : SameHeaders (readerKey p b fit) (metadata (wordView m) b.arena)
      (metadata (model.word s) b.arena) := fun i hdr => (left i hdr).symm
  unfold readerAnswer
  apply visitedStatus (k := readerKey p b fit)
  intro dest count queue i n reached fits
  exact agree i (loan.metadataPublic dest count queue i n (back.reaches reached) fits)

theorem ReaderReport.paired (verified : Equal (StreamRead.requirements model))
    (h : ReaderReport model b fit m pub es) (other : ReaderReport model b fit t pub' fs)
    (agree : HeaderAgreement b m t pub) (reach : reachesReader b.q fit) :
    es = fs ∧ (readerAnswer b fit m).status = (readerAnswer b fit t).status ∧
      SameOutput b.q (answer b m) (answer b t) := by
  have status := h.status verified agree
  refine ⟨h.same verified other agree,status,?_⟩
  rw [readerDecision m reach,readerDecision t reach]
  cases l : readerAnswer b fit m <;> cases r : readerAnswer b fit t <;>
    rw [l,r] at status <;> first | exact .invalid | (simp [StreamRead.Result.status] at status; done) | skip
  exact .sent _ _ _ (StreamRead.copied_length _ _ _ _ l) (StreamRead.copied_length _ _ _ _ r)

end Quic.StreamFrame.Registered
