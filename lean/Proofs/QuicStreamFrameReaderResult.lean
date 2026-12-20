import Proofs.QuicStreamFrameReaderFacts
import Proofs.QuicStreamFrameEffect

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {fit : representable b.q}
    {m t u : Bytes} {status : Address} {slots xs : List (Nat × Address)}

theorem readerDecision (m : Bytes) (reach : reachesReader b.q fit) :
    answer b m = match readerAnswer b fit m with
    | .copied bytes => .sent (plan b.q fit) (header b.q fit (plan b.q fit) ++ bytes)
    | _ => .invalid := by
  obtain ⟨allowed,active,room,positive⟩ := reach
  have data : ¬ (b.q.count = 0 ∧ (!b.q.fin) = true) := by
    rintro ⟨zero,no⟩
    rw [active.resolve_left (fun ne => ne zero)] at no
    contradiction
  have space : ¬ (b.q.room < overhead b.q fit ∨ b.q.room = overhead b.q fit ∧ 0 < b.q.count) := by
    omega
  simp only [answer,outcome,reference,allowed,Bool.not_true,Bool.false_eq_true,if_false,
    dif_pos fit,if_neg data,if_neg space]
  rfl

theorem payloadCount (reach : reachesReader b.q fit) :
    b.q.start + overhead b.q fit + (plan b.q fit).count ≤ b.wire.size :=
  read_fits _ _ reach.2.2.1

theorem Geometry.payloadWithin (g : Geometry p b) (reach : reachesReader b.q fit)
    {v : Address} (hit : (payloadArea b fit).Contains v) :
    b.wire.Contains v ∧ b.output.toNat + (b.q.start + overhead b.q fit) ≤ v.toNat := by
  have room := payloadCount reach
  have positive : 0 < (plan b.q fit).count := by
    simp only [Region.Contains,payloadArea] at hit
    omega
  have eq : (payloadBase b fit).toNat = b.output.toNat + (b.q.start + overhead b.q fit) :=
    offset_nat g.wire room positive
  simp only [Region.Contains,payloadArea,eq] at hit
  change b.q.start + overhead b.q fit + _ ≤ b.q.start+b.q.room at room
  simp only [Region.Contains,Buffers.wire]
  omega

theorem ReaderEffect.notWritten (h : ReaderEffect b fit m t u status)
    (g : Geometry p b) (reach : reachesReader b.q fit)
    (v : Address) (away : ¬ b.wire.Contains v) : u v.toNat = t v.toNat :=
  h.kept v fun hit => away (g.payloadWithin reach hit).1

theorem ReaderEffect.scratch (h : ReaderEffect b fit m t u status)
    (g : Geometry p b) (reach : reachesReader b.q fit)
    (v : Address) (hit : (b.scratch p).Contains v) : u v.toNat = t v.toNat :=
  h.notWritten g reach v fun wire => g.wireStack v wire (submem (Geometry.scratchStack _ _) hit)

theorem ReaderEffect.saved (h : ReaderEffect b fit m t u status)
    (g : Geometry p b) (reach : reachesReader b.q fit)
    (bank : Installed p b m t slots) : Saved p b u slots := by
  constructor
  intro d w live
  exact (sameWord g.scratch (bank.aligned d w live).1 (h.scratch g reach)).trans
    (bank.value d w live)

theorem ReaderEffect.failure (h : ReaderEffect b fit m t u status)
    (g : Geometry p b) (reach : reachesReader b.q fit) (bank : Installed p b m t slots)
    (bad : status ≠ 0) : answer b m = .invalid ∧ Effect p b m u .invalid := by
  constructor
  · rw [readerDecision m reach]
    rw [h.code] at bad
    cases eq : readerAnswer b fit m <;> rw [eq] at bad
    · exact (bad rfl).elim
  refine ⟨⟨rfl,?_,by simp [Result.status],by simp,?_⟩,?_,?_⟩
  · intro i hi
    have hit := g.recordHit hi
    have away := (List.pairwise_cons.mp g.apart).1 b.wire (by simp) _ hit
    exact congrArg UInt8.toBitVec ((h.notWritten g reach _ away).trans (bank.record g hit))
  · intro i hi guard
    have early : i < b.q.start := guard.resolve_right (fun eq => by
      have := eq.1;contradiction)
    have pos : (address b.output i).toNat = b.output.toNat+i :=
      offset_nat g.wire (d := i) (w := 1) hi (by decide)
    have away : ¬ (payloadArea b fit).Contains (address b.output i) := by
      intro hit
      have := (g.payloadWithin reach hit).2
      omega
    exact congrArg UInt8.toBitVec ((h.kept _ away).trans (bank.wire g (g.wireHit hi)))
  · intro v away
    exact (h.notWritten g reach v away.2.1).trans (bank.outside v away.2.2.2)
  · intro _ v away wire
    exact (h.notWritten g reach v wire).trans (bank.outside v away)

theorem ReaderEffect.success (h : ReaderEffect b fit m t u status)
    (reach : reachesReader b.q fit) (ok : status = 0) :
    ∃ xs, readerAnswer b fit m = .copied xs ∧ xs.length = (plan b.q fit).count ∧
      answer b m = .sent (plan b.q fit) (header b.q fit (plan b.q fit) ++ xs) ∧
      StreamRead.snapshot (byteView u) (payloadBase b fit) (plan b.q fit).count = xs := by
  rw [readerDecision m reach]
  rw [h.code] at ok
  cases eq : readerAnswer b fit m <;> rw [eq] at ok
  · rename_i xs
    exact ⟨xs,rfl,StreamRead.copied_length _ _ _ _ eq,rfl,h.copy _ eq⟩
  · contradiction
  · contradiction

end Quic.StreamFrame.Registered
