import Proofs.QuicRefStreamRV
import Expected.QuicRefAckedRISCV64FindRaw
import Proofs.QuicRefAckedRISCV64Context
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {es : List RefStream.Registered.TraceEvent}

theorem FindRun.raw (h : FindRun a l s es t) : findRaw a l s t := by
  obtain ⟨c,call,map,_,run⟩ := h
  have go : (RefStream.RISCV64.retireSteps (RefStream.RISCV64.steps c.input.path)).run s = .ok true t :=
    run.2.1
  rw [RefStream.RISCV64.Context.input,call,map] at go
  exact go

theorem findRaw_unique {u : RAMMachine} (left : findRaw a l s t) (right : findRaw a l s u) :
    t = u := by
  unfold findRaw at left right
  have same := left.symm.trans right
  cases same
  rfl

theorem FindStart.total (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∃ es t, FindRun a (d.load .find) s es t := by
  obtain ⟨c,call,map,_,entry⟩ := h.admit e z
  obtain ⟨t,run⟩ := RefStream.RISCV64.linux_equal.terminationAndBounds.1
    (d.load .find) (lookupState c s) entry
  refine ⟨_,t.machine,c,call.trans (findCall_eq e d s),map,entry,rfl,run.2.1,run.2.2⟩

end Quic.RefAcked.RISCV64
