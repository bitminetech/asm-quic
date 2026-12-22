import Expected.QuicFrameAckRISCV64FinishRanges

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def rangeLog (z : Recovery a) (x : Packet) (delay count largest first : Nat) (suffix tail : Wire) :
    List (Observation (children z).Log) :=
  let lo := largest-first
  let rs := [Range.mk lo largest]
  loopStartLog a x delay suffix (pairChildren a (recoveryChildren z)) ++
    ((rangePlan a x (recoveryChildren z)).log count lo 1 tail ++
      exitLog z x (rangesEnd count lo rs tail))

def parserLog (z : Recovery a) (x : Packet) : List (Observation (children z).Log) :=
  match triple x.wire with
  | none => shortLog a x (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z))))
  | some (largest,delay,count,suffix) =>
    if x.nextPN.toNat ≤ largest then unsentLog a x (singleChildren a (pairChildren a (recoveryChildren z)))
    else
      match Quic.FrameAck.decode suffix with
      | none => throughFirstLog a x delay suffix (pairChildren a (recoveryChildren z)) ++
          (failedShort a.b).map Observation.step
      | some (first,tail) =>
        if first ≤ largest then rangeLog z x delay count largest first suffix tail
        else limitedLog a x delay suffix (pairChildren a (recoveryChildren z)) ++
          (failedRange a.b).map Observation.step

def plan (z : Recovery a) (x : Packet) (es : RecoveryTrace) :=
  parserLog z x ++ completionLog z x.result es

variable {x : Packet} {delay prior count : Nat} {rs : List Range} {wire : Wire}

end Quic.FrameAck.RISCV64
