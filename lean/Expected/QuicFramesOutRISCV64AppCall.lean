import Expected.QuicFramesOutRISCV64Platform
import Expected.QuicFramesOutAppLayout
import Expected.QuicAppFramesRISCV64Machine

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

def appFoot (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, (Region.mk (scratchAt .linuxRV a.b 0) 32).Contains v ∧
    (a.physical v).toNat = i

def appGuest (a : Invocation) (d : AppMap .linuxRV)
    (q : Quic.FramesOut.State) (s : RAMMachine) : AppFrames.RISCV64.Invocation :=
  ⟨s,a.calls (appSite .linuxRV),d.calls,appBuf .linuxRV a.b q (a.b.entry+850) d.targets,
    a.publicHeader,a.payloadLoan,a.physical,a.executable,a.readable,appFoot a⟩

structure AppImage (a : Invocation) (d : AppMap .linuxRV) where
  text : AppText .linuxRV a.b d.targets
  link : AppFrames.Registered.Resolved (a.calls (appSite .linuxRV)) d.calls
  target : ∀ i, d.targets (AppFrames.Registered.callSite i).kind = (d.calls i).actualEntry
  aligned : (a.b.child .application).toNat % 4 = 0
  executable : ∀ v, (appText .linuxRV a.b).Contains v → a.executable v
  wrapper : readsImage (mappedRead a.physical a.initial) (a.b.child .application)
    (AppFrames.Registered.fetchImage .linuxRV)
  fixed : ∀ v, (appText .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ AppFrames.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.child .application + BitVec.ofNat 64 off)
      (AppFrames.RISCV64.halfword off) (AppFrames.RISCV64.halfword (off + 2))
  nested : ∀ q s, (∀ v : Quic.Baseline.Address, untouched .linuxRV a.b v →
      (mappedBytesView a.physical s) v.toNat = (mappedBytesView a.physical a.initial) v.toNat) →
    AppFrames.RISCV64.Loaded (a.calls (appSite .linuxRV)) (appGuest a d q s) →
    AppFrames.RISCV64.Images (appGuest a d q s) d.writer d.ring

abbrev AppLog := List (AppFrames.Registered.Observation
  (AppFrames.Registered.NestedLog AppFrames.RISCV64.PutLog AddRef.RISCV64.Event StreamRef.RISCV64.Event
    RangesRemove.RISCV64.Event))

def appSteps (u : AppFrames.RISCV64.Invocation) (d : AppMap .linuxRV) :=
  let indexed := AppFrames.RISCV64.indexChildren u (AppFrames.RISCV64.writerChild u d.writer d.ring)
  let rest := AppFrames.RISCV64.recordChildren u (AppFrames.RISCV64.markChildren u indexed)
  AppFrames.RISCV64.gateChildren u d.ring
    (AppFrames.Registered.withVarint (α := AppFrames.RISCV64.PutLog) rest (AppFrames.RISCV64.putRun u) (fun _ _ _ => False))

def appRun (a : Invocation) (d : AppMap .linuxRV) (s t : RAMMachine) :=
  ∃ q, let u := appGuest a d q s
       AppFrames.Registered.First AppFrames.RISCV64.engine .linuxRV u.b (appSteps u d) s t

def appChecked (a : Invocation) (d : AppMap .linuxRV) (s t : RAMMachine) (es : AppLog) :=
  ∃ q, let u := appGuest a d q s
       AppFrames.RISCV64.Loaded (a.calls (appSite .linuxRV)) u ∧
       ∃ img : AppFrames.RISCV64.Images u d.writer d.ring,
         AppFrames.Registered.Route AppFrames.RISCV64.engine .linuxRV u.b (AppFrames.RISCV64.children img) es s t ∧
         AppFrames.Registered.cost (AppFrames.Registered.charge .linuxRV) es ≤ AppFrames.Registered.budget u.b

def appChildren (a : Invocation) (d : AppMap .linuxRV) (rest : Children RAMMachine) :=
  withApplication rest (appRun a d) (appChecked a d)

end Quic.FramesOut.RISCV64
