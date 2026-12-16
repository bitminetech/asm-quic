import Expected.QuicRefAckedRISCV64
import Expected.QuicRefLostRISCV64
import Expected.QuicRecordGoneRISCV64Checked
import Expected.QuicRecordGoneModel

noncomputable section

namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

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
  callees := Equal (Space.RISCV64.registered).Requirements ∧
    Equal (RefAcked.Registered.requirements RefAcked.RISCV64.registered) ∧
    Equal (RefLost.Registered.requirements RefLost.RISCV64.registered)

def LinuxExpected : Prop := Equal (requirements (registered))

end Quic.RecordGone.RISCV64
