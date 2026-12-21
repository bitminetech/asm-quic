import Expected.QuicConnTellPayload
import Expected.QuicConnTellRISCV64Platform
import Expected.QuicCopyRISCV64Baseline

noncomputable section
namespace Quic.ConnTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile Public)

def throughCopy (key : Bool) (a : Invocation) (s t : RAMMachine) (es : List Quic.Copy.RISCV64.Event) : Prop :=
  Quic.Copy.RISCV64.ObservedReplay s es t ∧
  (∀ e ∈ es, ∀ key, e.pc ≠ continuation (a.calls (copySite .linuxRV key))) ∧
  t.regs.get? .PC = some (continuation (a.calls (copySite .linuxRV key)))

def copyWitness (key : Bool) (a : Invocation) (s t : RAMMachine) (es : List Copy.Registered.Access) : Prop :=
  ∃ raw, throughCopy key a s t raw ∧ es = raw.map Quic.Copy.RISCV64.registeredAccess ∧
    ∃ d : Quic.Copy.RISCV64.Input, d.call.state = s ∧ d.physicalAt = a.physical ∧
      Quic.Copy.RISCV64.Loaded (a.calls (copySite .linuxRV key)) d ∧
      Quic.Copy.RISCV64.registered.run (a.calls (copySite .linuxRV key)) d es ⟨t, a.physical⟩

def copyRun (a : Invocation) (s t : RAMMachine) := ∃ key raw, throughCopy key a s t raw

def copyChildren (a : Invocation) (rest : Children RAMMachine) :=
  withCopy rest (copyRun a) (fun s t es => ∃ key, copyWitness key a s t es)

end Quic.ConnTell.RISCV64
