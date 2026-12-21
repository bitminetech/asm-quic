import Expected.QuicPacketBuildZeroCall
import Expected.QuicPacketBuildRISCV64Platform
import Expected.QuicZeroRISCV64Baseline

noncomputable section
namespace Quic.PacketBuild.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile Public)

def throughZero (a : Invocation) (s t : RAMMachine) (es : List Quic.Zero.RISCV64.Event) : Prop :=
  Quic.Zero.RISCV64.ObservedReplay s es t ∧
  (∀ e ∈ es, e.pc ≠ continuation (a.calls (zeroSite .linuxRV))) ∧
  t.regs.get? .PC = some (continuation (a.calls (zeroSite .linuxRV)))

def zeroWitness (a : Invocation) (s t : RAMMachine) (es : List Zero.Registered.Access) : Prop :=
  ∃ raw, throughZero a s t raw ∧ es = raw.map Quic.Zero.RISCV64.registeredAccess ∧
    ∃ d : Quic.Zero.RISCV64.Input, d.call.state = s ∧ d.physicalAt = a.physical ∧
      Quic.Zero.RISCV64.Loaded (a.calls (zeroSite .linuxRV)) d ∧
      Quic.Zero.RISCV64.registered.run (a.calls (zeroSite .linuxRV)) d es ⟨t, a.physical⟩

def zeroRun (a : Invocation) (s t : RAMMachine) := ∃ raw, throughZero a s t raw

def zeroChildren (a : Invocation) (rest : Children RAMMachine) :=
  withZero rest (zeroRun a) (zeroWitness a)

end Quic.PacketBuild.RISCV64
