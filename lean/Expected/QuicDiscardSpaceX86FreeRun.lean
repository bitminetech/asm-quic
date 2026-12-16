import Expected.QuicDiscardSpaceX86FreeEnv
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceX86

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered


def FreeRun {os : OS} {l : Load os.profile} (d : Children l) (k : BufferKind) (s : Cpu) (es : List Event) (t : Cpu) : Prop :=
  HeapFree.X86_64.Steps (d.load k.site).actualEntry es s t ∧
    t.rip = continuation (d.load k.site)

def freeRaw {os : OS} {l : Load os.profile} (d : Children l) (k : BufferKind) (s t : Cpu) : Prop :=
  ∃ es, FreeRun d k s es t

end Quic.DiscardSpace.Machine.X86_64
