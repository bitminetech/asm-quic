import Expected.QuicWinsockARM64
import Expected.QuicShellNowPlan

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (Engine plus)
open Quic.HeapFree.Registered (Event)
open Arm64
open Quic.Winsock.ARM64 (words observe)

def prog (p : Key) := Program.ofWords p.entry (words (image .arm).code)

def engine (p : Key) : Engine State where
  pc := State.pc
  step s :=
    match s.status with
    | .Running => do
      let i ← (prog p).fetchMem s.mem s.pc
      pure (observe s i,(prog p).evalInst i s)
    | _ => none

end Quic.ShellNow.ARM64
