import Expected.QuicRefAckedRISCV64Checked
import Expected.QuicRefAckedModel
import Expected.QuicStreamAckedRISCV64

noncomputable section

namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

def ABI (a : Invocation) (s : RAMMachine) :=
  s.regs.get? .PC = some (buffers a).ret ∧
  (∀ r, ¬ StreamLoss.RVBody.scratch r → a.initial.regs.get? r = s.regs.get? r) ∧
  (∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?) ∧
  RetainsRAM a.initial s

noncomputable def registered : Model .linuxRV where
  Initial := Invocation
  State := RAMMachine
  Log := History
  Deployment := Deployment
  buffers := buffers
  before := fun a => mappedBytesView a.physical a.initial
  after := fun a s => mappedBytesView a.physical s
  input := fun a => a.input
  entry := Ready
  run := fun _ a z => rawReturn a z
  checked := fun _ a z => Checked a z
  count := History.count
  status := fun s => s.regs.get? .x10
  abi := ABI
  callees := Equal (RefStream.RISCV64.registered).Requirements ∧
    Equal (StreamResetAcked.RISCV64.registered).Requirements ∧
    Equal (StreamAcked.Registered.requirements (StreamAcked.RISCV64.registered))

def LinuxExpected : Prop := Equal (requirements (registered))

end Quic.RefAcked.RISCV64
