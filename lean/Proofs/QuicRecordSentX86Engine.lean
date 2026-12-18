import Expected.QuicRecordSentX86Engine
import Expected.QuicRecordSentExecution

namespace Quic.RecordSent.X86_64

open Quic.RecordSent.Registered

theorem deterministic : Deterministic engine := by
  intro base s e u e' u' h h'
  obtain ⟨_, i, loaded, rfl, rfl⟩ := h
  obtain ⟨_, j, loaded', rfl, rfl⟩ := h'
  cases Option.some.inj (loaded.symm.trans loaded')
  exact ⟨rfl, rfl⟩

end Quic.RecordSent.X86_64
