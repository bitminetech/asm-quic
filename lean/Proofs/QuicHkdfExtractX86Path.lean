import Expected.QuicHkdfExtractX86Trace
import Proofs.QuicHkdfExtractX86Serial

namespace Quic.HkdfExtract.X86_64
open X86 Crypto.X86_64 Crypto.HMACSHA256.X86_64

def Grants.authority (g : Grants) : Crypto.Baseline.Authority := ⟨g.read,g.write,g.execute⟩

theorem path {base : Val} {s t : Cpu} {trace : List Event} {g : Grants}
    (run : LinkedExecution base g.authority s trace t) : Run base g s trace t := by
  induction run with
  | nil s => exact .nil s
  | localStep step _ ih =>
    cases step with
    | localStep member fetch _ live forward data allowed =>
      exact .step member fetch live forward data allowed ih
  | shaCall callee _ ih =>
    refine .sha callee.execution ?_ ?_ ih
    · rw [callee.steps]
      exact callee.returned
    · intro e he
      exact ⟨fun p hp => (callee.fetch p ⟨e,he,hp⟩).symm,callee.data e he⟩

end Quic.HkdfExtract.X86_64
