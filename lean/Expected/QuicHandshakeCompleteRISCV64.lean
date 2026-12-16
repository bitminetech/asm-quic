import Expected.QuicHandshakeCompleteRISCV64Checked
import Expected.QuicHandshakeCompleteModel
import Expected.QuicDiscardSpaceRISCV64

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

def ABI (a : Invocation) (s : RAMMachine) :=
  s.regs.get? .PC = some (buffers a).ret ∧
  (∀ r, ¬ r ∈ [.PC,.nextPC,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31] → a.initial.regs.get? r = s.regs.get? r) ∧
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
  count := count
  status := fun s => s.regs.get? .x10
  abi := ABI
  callees := Equal (DiscardSpace.Registered.requirements (DiscardSpace.Machine.RISCV64.registered))

def LinuxExpected : Prop := Equal (requirements (registered))

end Quic.HandshakeComplete.Machine.RISCV64
