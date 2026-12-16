import Expected.QuicRefLostARM64Entry
import Expected.QuicRefLostLossLink
import Expected.QuicStreamLostARM64

namespace Quic.RefLost.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered


def lossOS : OS → StreamLoss.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

structure StreamEnv {os : OS} {l : Load os.profile} {d : Children l}
    (a : Invocation os) (z : LossLink d) where
  loan : StreamLoss.Registered.Loan
  code : StreamCode z (buffers a) loan
  installed : ∀ m : Memory,
    (∀ v, ¬ ((buffers a).stackWrite os.profile).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v n, m.canExec v n = a.initial.mem.canExec v n) →
    StreamLoss.Registered.Holds (bytes m) (streamText d) (StreamLost.Linked.text os.profile) ∧
    StreamLoss.ARM64.HasImage (d.load .stream).actualEntry m ∧
    RangesAdd.ARM64.HasImage z.ranges.actualEntry m

end Quic.RefLost.ARM64
