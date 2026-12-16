import Expected.QuicConfirmARM64FreeEnv
import Expected.QuicConfirmSites
import Expected.QuicSpaceARM64

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered


def FreeRun {os : OS} {l : Load os.profile} (d : Children l) (s : State) (es : List Event) (t : State) : Prop :=
  HeapFree.ARM64.Steps (d.load Site.tls).actualEntry es s t ∧
    t.pc = continuation (d.load Site.tls)

def freeRaw {os : OS} {l : Load os.profile} (d : Children l) (s t : State) : Prop :=
  ∃ es, FreeRun d s es t

end Quic.Confirm.Machine.ARM64
