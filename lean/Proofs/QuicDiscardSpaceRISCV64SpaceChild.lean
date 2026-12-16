import Proofs.QuicSpaceRV
import Expected.QuicDiscardSpaceRISCV64SpaceRaw
import Proofs.QuicDiscardSpaceRISCV64SpaceAdmit
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

variable {d : Children l} {es : List Space.Registered.TraceEvent}

theorem SpaceRun.raw (h : SpaceRun a l s es t) : spaceRaw s t := by
  obtain ⟨c,_,_,_,run⟩ := h
  exact run.2.1

theorem spaceRaw_unique {u : RAMMachine} (left : spaceRaw s t) (right : spaceRaw s u) :
    t = u := by
  unfold spaceRaw at left right
  have same := left.symm.trans right
  cases same
  rfl

theorem SpaceStart.total (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∃ es t, SpaceRun a (d.load .space) s es t := by
  obtain ⟨c,call,map,_,entry⟩ := h.admit e z
  obtain ⟨t,run⟩ := Space.RISCV64.linux_equal.terminationAndBounds.1
    (d.load .space) (pnState c s) entry
  refine ⟨_,t.machine,c,call.trans (spaceCall_eq e d s),map,entry,rfl,run.2.1,run.2.2⟩

end Quic.DiscardSpace.Machine.RISCV64
