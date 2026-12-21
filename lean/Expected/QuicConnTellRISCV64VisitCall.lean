import Expected.QuicConnTellVisitCall
import Expected.QuicConnTellRISCV64Platform
import Expected.QuicStreamTellRISCV64Machine

noncomputable section
namespace Quic.ConnTell.RISCV64
open Quic.ConnTell.Registered
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.TPRead.Registered (readsImage)

def visitFootprint (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, i = (a.physical v).toNat ∧
    (Region.mk (scratchAt .linuxRV a.b 16) 24).Contains v

def visitInput (a : Invocation) (z : VisitLinks .linuxRV) (s : RAMMachine)
    (prior : List Nat) (x : Stream) (xs : List Stream) (tx : List Nat) : StreamTell.RISCV64.Invocation :=
  ⟨s,a.calls (visitSite .linuxRV),z.calls,z.args a.b a.calls prior x xs,x.queue,tx,
    a.physical,a.executable,a.readable,visitFootprint a⟩

def visitRun (a : Invocation) (z : VisitLinks .linuxRV) (s t : RAMMachine) : Prop :=
  ∃ prior x xs tx,
    let d := visitInput a z s prior x xs tx
    StreamTell.Registered.First StreamTell.RISCV64.engine .linuxRV d.b (StreamTell.RISCV64.allCalls d z.inner z.deps) s t

def visitWitness (a : Invocation) (z : VisitLinks .linuxRV) (s t : RAMMachine) (es : VisitLog) : Prop :=
  ∃ prior x xs tx,
    let d := visitInput a z s prior x xs tx
    StreamTell.RISCV64.Loaded (a.calls (visitSite .linuxRV)) d ∧
    StreamTell.RISCV64.Images d z.inner z.deps ∧
    StreamTell.Registered.Route StreamTell.RISCV64.engine .linuxRV d.b (StreamTell.RISCV64.allCalls d z.inner z.deps) es s t

def visitChildren (a : Invocation) (z : VisitLinks .linuxRV) (rest : Children RAMMachine) :=
  withVisit rest (visitRun a z) (visitWitness a z)

def visitFixed (a : Invocation) (s : RAMMachine) : Prop :=
  PlatformFrame a s

structure VisitImage (a : Invocation) (z : VisitLinks .linuxRV) : Prop where
  span : VisitSpan .linuxRV a.b a.calls z
  aligned : (a.b.child .streamTell).toNat % 4 = 0
  wrapper : readsImage (mappedRead a.physical a.initial) (a.b.child .streamTell)
    (StreamTell.Registered.fetchImage .linuxRV)
  executable : ∀ v, (visitCode .linuxRV a.b).Contains v → a.executable v
  protectedCode : ∀ v, (visitCode .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ StreamTell.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.child .streamTell + BitVec.ofNat 64 off)
      (StreamTell.RISCV64.halfword off) (StreamTell.RISCV64.halfword (off + 2))
  images : ∀ prior x xs tx s, visitFixed a s →
    StreamTell.RISCV64.Images (visitInput a z s prior x xs tx) z.inner z.deps

end Quic.ConnTell.RISCV64
