import Expected.QuicOnAckRISCV64ThroughTimer

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

open Quic.RISCV64.WordRAM

structure Code (a : Invocation) where
  space : SpaceImage a
  record : RecordImage a
  gone : GoneImage a
  sample : SampleImage a
  detect : DetectImage a
  growth : GrowthImage a
  tidy : TidyEnv a
  timer : TimerAccess a

def children (a : Invocation) (y : GoneEnv a) (env : DetectEnv a) := (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))))

end Quic.OnAck.RISCV64
