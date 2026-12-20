import Expected.QuicAppFramesIndexCall
import Proofs.QuicAppFramesIndex
import Proofs.QuicAppFramesReadWord

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)

variable {p : Profile} {b : Buffers}

theorem indexReplay (m : StreamAt.Registered.Machine p)
    (cert : Equal m.Requirements) (l : Load p) (s : m.State) (entry : m.admitted l s) :
    ∃ t, m.fetched l s (StreamAt.Registered.trace p (m.publicKey l s)) t ∧
      m.status t = some 0 ∧ m.returned l s t ∧ m.Output s t ∧
      StreamAt.Registered.Footprint p (m.publicKey l s) := by
  obtain ⟨t,run⟩ := cert.terminationAndBounds.1 l s entry
  exact ⟨t,run,cert.referenceStatus l _ _ _ entry run,
    cert.callingConvention.2 l _ _ _ entry run,cert.referenceOutput l _ _ _ entry run,
    cert.memoryBounds l _ _ _ entry run⟩

end Quic.AppFrames.Registered
