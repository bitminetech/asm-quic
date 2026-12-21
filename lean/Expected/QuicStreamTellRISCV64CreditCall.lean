import Expected.QuicStreamTellCredit
import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicStreamCreditRISCV64Baseline

noncomputable section
namespace Quic.StreamTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

open Quic.RISCV64.WordRAM

def creditGuest (a : Invocation) (s : RAMMachine) : Quic.StreamCredit.RISCV64.Guest :=
  ⟨s,mapping a s,a.physical,a.footprint,creditArgs a.b,childSP .linuxRV a.b⟩

structure CreditImage (a : Invocation) : Prop where
  span : CreditSpan .linuxRV a.b
  aligned : (a.b.child .credit).toNat % 4 = 0
  protectedCode : ∀ v, (creditCode .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  image : ∀ i, i < Quic.StreamCredit.RISCV64.fetchBytes.length →
    Quic.HeapFree.RISCV64.mappedRead a.physical a.initial (a.b.child .credit + BitVec.ofNat 64 i) =
      Quic.StreamCredit.RISCV64.fetchBytes[i]!
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame a.footprint s t →
    ∀ off ∈ Quic.StreamCredit.RISCV64.sites,
    InitialFetchGranules (mapping a s) t (a.b.child .credit + BitVec.ofNat 64 off)
      (Quic.StreamCredit.RISCV64.halfword off) (Quic.StreamCredit.RISCV64.halfword (off+2))
  read : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame a.footprint s t →
    ∀ v ∈ Quic.StreamCredit.readAddresses (creditArgs a.b),
    Quic.StreamCredit.RISCV64.WordUnchanged (creditGuest a s) t v →
    Quic.StreamCredit.RISCV64.ReadGrant (mapping a s) t v
  write : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame a.footprint s t →
    ∀ v ∈ Quic.StreamCredit.writeAddresses (creditArgs a.b),
    OrdinaryWordWrite t v (a.physical v)

def creditWitness (a : Invocation) (s t : RAMMachine) (es : CreditLog) : Prop :=
  Quic.StreamCredit.RISCV64.Loaded (a.calls (creditSite .linuxRV)) (creditGuest a s) ∧
  (Quic.StreamCredit.RISCV64.registered).run (a.calls (creditSite .linuxRV)) (creditGuest a s) es {creditGuest a s with machine := t}

def creditRun (a : Invocation) (s t : RAMMachine) : Prop :=
  ∃ es, (Quic.StreamCredit.RISCV64.registered).run (a.calls (creditSite .linuxRV)) (creditGuest a s) es {creditGuest a s with machine := t}

def creditChildren (a : Invocation) (rest : Children RAMMachine) :=
  withCredit rest (creditRun a) (creditWitness a)

end Quic.StreamTell.RISCV64
