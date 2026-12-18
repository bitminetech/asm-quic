import Expected.QuicPeerStreamMachine
import Proofs.QuicPeerStreamIndependent

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
variable {b : Buffers} {x y : Bytes} {r : Resources b x}

theorem unchangedDirectory (r : Resources b x) : ValidDirectory r (before r) := by
  unfold before
  refine ⟨[],?_,?_,?_,?_,?_,?_⟩
  · exact r.input.header
  · exact r.input.distinct
  · exact r.input.chain
  · exact Eq.symm (Nat.add_zero _)
  · exact r.input.peerCount
  · rw [List.length_nil,Nat.zero_add]
    exact lengthBound r.input.directory

theorem validRun (r : Resources b x) (over : ¬ param r 2168 ≤ ordinal r)
    (start : ¬ ordinal r < param r 2160) :
    ValidDirectory r (openThrough r.layout (initiator r) (before r) (param r 2160)
      (ordinal r - param r 2160)).arena := by
  obtain ⟨added,h⟩ := progress r.input.directory (initiatorBound r)
    (k := param r 2160) (later := ordinal r - param r 2160)
    (by have := ordinalBound r;omega) rfl
  refine ⟨added,h.directory.header,h.directory.distinct,h.directory.chain,h.count,?_,h.capacity⟩
  have short : added.length ≤ ordinal r - param r 2160 + 1 := by
    cases h.terminal with
    | full len _ _ _ => omega
    | complete len _ _ => omega
  change readLE _ _ _ ≤ param r 2168
  unfold before
  rw [h.count]
  omega

theorem validReference (r : Resources b x) : ValidDirectory r (expected r).arena := by
  rw [referenceSplit]
  split
  · exact unchangedDirectory r
  cases found r with
  | some => exact unchangedDirectory r
  | none =>
    simp only [missingResult,localResult,peerResult,peerRun]
    split
    · exact unchangedDirectory r
    split
    · exact unchangedDirectory r
    next over =>
      split
      · exact unchangedDirectory r
      next start => exact validRun r over start

theorem validActual (r : Resources b x) (same : Agree b.extent y (expected r).arena) :
    ValidDirectory r y := by
  obtain ⟨added,header,distinct,links,count,limit,size⟩ := validReference r
  have d : Directory r.layout b.extent (expected r).arena (added ++ r.members) :=
    ⟨r.input.bounds,header,distinct,links⟩
  have chain := same.directory d
  refine ⟨added,chain.header,distinct,chain.chain,?_,?_,size⟩
  · rw [same.read (countRoom r),count]
  · rw [same.read (countRoom r)]; exact limit

end Quic.PeerStream.Registered
