import Expected.QuicRefLostRISCV64StreamEnv
noncomputable section

namespace Quic.RefLost.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered


open Quic.SetLossTimer.RFC9002 (First)

variable {l : Load .linuxRV} {d : Children l}

def streamRaw (z : LossLink d) (p : Buffers) (v : Address) (s t : RAMMachine) : Prop :=
  let b := streamBuffers z p v
  First (StreamLoss.RVBody.advance b) (fun u => u.regs.get? .PC = some b.ret) s t

def StreamRun (a : Invocation) (z : LossLink d) (v : Address)
    (s : RAMMachine) (es : List StreamLoss.RVBody.Event) (t : RAMMachine) : Prop :=
  ∃ c : StreamLoss.RVBody.Call, c.g.s = s ∧
    c.g.d.b = streamBuffers z (buffers a) v ∧
    c.g.physical = a.physical ∧ c.g.footprint = a.footprint ∧
    StreamLoss.Registered.Witness StreamLoss.RVBody.model c t es

end Quic.RefLost.RISCV64
