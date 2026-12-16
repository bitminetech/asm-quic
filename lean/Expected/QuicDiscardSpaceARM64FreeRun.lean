import Expected.QuicDiscardSpaceARM64FreeEnv
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceARM64

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered


def FreeRun {os : OS} {l : Load os.profile} (d : Children l) (k : BufferKind) (s : State) (es : List Event) (t : State) : Prop :=
  HeapFree.ARM64.Steps (d.load k.site).actualEntry es s t ∧
    t.pc = continuation (d.load k.site)

def freeRaw {os : OS} {l : Load os.profile} (d : Children l) (k : BufferKind) (s t : State) : Prop :=
  ∃ es, FreeRun d k s es t

end Quic.DiscardSpace.Machine.ARM64
