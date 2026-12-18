import Expected.QuicDerDigitsX86_64Baseline
import Expected.QuicDerTimeX86Engine

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DerTime.Registered

open Quic.DerDigits.X86_64

def children (os : OS) (l : Load os.profile) : Children Cpu where
  run _ s t := ∃ es, (registered os).run l s es t
  witness _ s t obs := ∃ es, obs = .digits es ∧ Loaded os l s ∧
    (registered os).run l s es t ∧ Equal (DerDigits.requirements (registered os))

end Quic.DerTime.X86_64
