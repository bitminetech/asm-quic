import Expected.QuicFramesOutRISCV64Platform
import Expected.QuicFramesOutPendingCall
import Models.QuicAppPendingRISCV64Baseline

noncomputable section
namespace Quic.FramesOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)

open Quic.RISCV64.WordRAM
open Quic.Expected.AppPending.RISCV64 (StableFrame DataGrant FetchGrant)
open Quic.Expected.AppPending.Baseline (connectionReadPlan slotReadPlan)

def queryReadPlan (b : Buffers) :=
  [(b.fp .linuxRV+112,8),(b.fp .linuxRV+120,8)] ++
  ((b.arena+928,8) :: connectionReadPlan b.connection ++
    b.slots.flatMap (fun x => slotReadPlan (b.stream x.index)))

structure PendingImage (a : Invocation) where
  text : PendingText .linuxRV a.b
  owner : ListOwner a.b (fun v => mappedBytes (mapping a a.initial) v 8)
  aligned : (a.b.child .pending).toNat%4 = 0
  image : ∀ i < Quic.AppPending.RISCV64.fetchImage.length,
    mappedRead a.physical a.initial (a.b.child .pending + BitVec.ofNat 64 i) =
      Quic.AppPending.RISCV64.fetchImage[i]!
  fixed : ∀ v, (pendingText .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  footprint : Nat → Prop
  protect : ∀ i, a.footprint i → footprint i
  reserve : ∀ i < 8, ¬ footprint (a.physical (a.b.fp .linuxRV + 128 + BitVec.ofNat 64 i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ t, StableFrame footprint s t →
    ∀ i ∈ Quic.AppPending.RISCV64.sites, FetchGrant (mapping a s) t (a.b.child .pending) i
  read : ∀ s, PlatformFrame a s → ∀ t, StableFrame footprint s t →
    ∀ loc ∈ queryReadPlan a.b, DataGrant (mapping a s) t loc.1 loc.2
  write : ∀ s, PlatformFrame a s → ∀ t, StableFrame footprint s t →
    OrdinaryWordWrite t (a.b.fp .linuxRV + 128) (a.physical (a.b.fp .linuxRV + 128))

def queryMachine {a : Invocation} (z : PendingImage a) (s : RAMMachine) :
    Quic.Expected.AppPending.RISCV64.Machine :=
  ⟨⟨a.physical,a.readable,a.executable,z.footprint⟩,s⟩

def queryLoad (a : Invocation) := (a.calls (pendingSite .linuxRV))

def pendingExec (a : Invocation) (s : RAMMachine) (es : PendingLog) (t : RAMMachine) :=
  Quic.Expected.AppPending.RISCV64.Executes (queryLoad a).actualEntry
    (Quic.Expected.AppPending.Baseline.returnPC (queryLoad a)) es s t

def pendingRaw (a : Invocation) (s t : RAMMachine) := ∃ es, pendingExec a s es t

def pendingChildren (a : Invocation) (rest : Children RAMMachine) :=
  withPending rest (pendingRaw a) fun s t es =>
    ∃ z : PendingImage a, ∃ args indices,
      let m := Quic.Expected.AppPending.RISCV64.registered
      let u := queryMachine z s
      m.entry (queryLoad a) args indices u ∧ m.run (queryLoad a) u es (queryMachine z t) ∧
        ∀ e ∈ es, Quic.Expected.AppPending.Baseline.Allowed .linuxRV (m.key (queryLoad a) args indices u) e

end Quic.FramesOut.RISCV64
