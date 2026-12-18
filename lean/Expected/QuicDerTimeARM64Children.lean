import Expected.QuicDerDigitsARM64Baseline
import Expected.QuicDerTimeARM64Engine

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DerTime.Registered

open Quic.DerDigits.ARM64

def children (os : OS) (l : Load os.profile) : Children State where
  run _ s t := ∃ es, (registered os).run l s es t
  witness _ s t obs := ∃ es, obs = .digits es ∧ Loaded os l s ∧
    (registered os).run l s es t ∧ Equal (DerDigits.requirements (registered os))

end Quic.DerTime.ARM64
