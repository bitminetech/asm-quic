import Expected.QuicRefLostX86Entry
import Expected.QuicRefLostLossLink
import Expected.QuicStreamLostX86_64

namespace Quic.RefLost.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered


def lossOS : OS → StreamLoss.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

structure StreamEnv {os : OS} {l : Load os.profile} {d : Children l}
    (a : Invocation os) (z : LossLink d) where
  loan : StreamLoss.Registered.Loan
  code : StreamCode z (buffers a) loan
  installed : ∀ m : Mem,
    (∀ v, ¬ ((buffers a).stackWrite os.profile).Contains v → m.read v = a.initial.mem.read v) →
    StreamLoss.Registered.Holds (bytes m) (streamText d) (StreamLost.Linked.text os.profile) ∧
    StreamLoss.X86_64.Image (d.load .stream).actualEntry m ∧
    RangesAdd.X86_64.HasImage z.ranges.actualEntry m
  executable : ∀ r ∈ [streamText d,rangeText z], ∀ v, r.Contains v →
    a.executable v ∧ canonical v = true

end Quic.RefLost.X86_64
