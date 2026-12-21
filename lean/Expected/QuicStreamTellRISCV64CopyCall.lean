import Expected.QuicStreamTellPayload
import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicCopyRISCV64Baseline

noncomputable section
namespace Quic.StreamTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def throughCopy (a : Invocation) (s t : RAMMachine) (es : List Quic.Copy.RISCV64.Event) : Prop :=
  Quic.Copy.RISCV64.ObservedReplay s es t ∧
  (∀ e ∈ es, e.pc ≠ continuation (a.calls (copySite .linuxRV))) ∧
  t.regs.get? .PC = some (continuation (a.calls (copySite .linuxRV)))

def copyWitness (a : Invocation) (s t : RAMMachine) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy a s t raw ∧ es = raw.map Quic.Copy.RISCV64.registeredAccess ∧
    ∃ d : Quic.Copy.RISCV64.Input, d.call.state = s ∧ d.physicalAt = a.physical ∧
      Quic.Copy.RISCV64.Loaded (a.calls (copySite .linuxRV)) d ∧
      Quic.Copy.RISCV64.registered.run (a.calls (copySite .linuxRV)) d es ⟨t, a.physical⟩

def copyRun (a : Invocation) (s t : RAMMachine) := ∃ raw, throughCopy a s t raw

def copyChildren (a : Invocation) (rest : Children RAMMachine) :=
  withCopy rest (copyRun a) (copyWitness a)

end Quic.StreamTell.RISCV64
