import Expected.QuicConfirmX86FreeEnv
import Expected.QuicConfirmSites
import Expected.QuicSpaceX86

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered


def FreeRun {os : OS} {l : Load os.profile} (d : Children l) (s : Cpu) (es : List Event) (t : Cpu) : Prop :=
  HeapFree.X86_64.Steps (d.load Site.tls).actualEntry es s t ∧
    t.rip = continuation (d.load Site.tls)

def freeRaw {os : OS} {l : Load os.profile} (d : Children l) (s t : Cpu) : Prop :=
  ∃ es, FreeRun d s es t

end Quic.Confirm.Machine.X86_64
