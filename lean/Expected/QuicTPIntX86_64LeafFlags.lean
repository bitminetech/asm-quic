import Requirements.QuicVlenX86_64
import Requirements.QuicVputX86_64

namespace Quic.TPInt.X86_64

open X86

def LeafDirectionExpected : Prop :=
  (∀ base s, Quic.Vlen.X86_64.Entry base s →
    (Quic.Vlen.X86_64.final base s).flags.df = s.flags.df) ∧
  (∀ base n s t events, Quic.Vput.X86_64.run base n s = some (t, events) →
    t.flags.df = s.flags.df)

end Quic.TPInt.X86_64
