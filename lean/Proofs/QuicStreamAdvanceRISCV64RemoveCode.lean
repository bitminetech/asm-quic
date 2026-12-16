import Proofs.QuicStreamAdvanceRISCV64Support
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace R
export Quic.RangesRemove.RISCV64 (RunContext ScalarInputs ScalarRegisters Platform LoadedEntry CallEntry callTrace count index capacity Traced)
end R

variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

theorem remove_pos (e : Loaded l a) (srv : Services a d) :
    d.actualCall = l.actualEntry + 62 ∧
    d.actualEntry = (buffers a).rangesPC .linuxRV ∧
    Remove.returnPC d = l.actualEntry + 66 := by
  have base : l.actualEntry = (buffers a).entry := by change _ = a.caller.actualEntry;rw [e.caller]
  have target : removeLoad l d := e.caller ▸ srv.linked
  have pos := remove_positions e.incoming.1 target base
  rw [base]
  exact pos

theorem removeLink (e : Loaded l a) (srv : Services a d) (ctl : Control a s) :
    Remove.Linked .linuxRV d (mappedRead a.physical s) (listBlock (buffers a)
      (streamOf a)) := by
  have base : l.actualEntry = (buffers a).entry := by change _ = a.caller.actualEntry;rw [e.caller]
  have target : removeLoad l d := e.caller ▸ srv.linked
  apply remove_link e.geometry (slot_fit a.input.queue.slot) e.incoming.1 target base
  apply remove_window
  intro i hi
  have here : ((buffers a).code .linuxRV).Contains ((buffers a).entry + BitVec.ofNat 64 i) :=
    address_inside _ e.geometry.codeValid hi
  rw [keptRead e ctl.call _ (Or.inl here),← base]
  exact e.wrapperCode i hi

theorem removal_frame (ctl : Control a s) {t : RAMMachine}
    (fr : ResidentFrame (removalFootprint a) s t) : CallFrame a t :=
  ctl.call.trans ⟨fr.1,(fun i hi => fr.2 i (Or.inl hi)),fr.retains⟩

theorem list_address (a : Invocation) : listAddress a = listPtr (buffers a) (streamOf a) := rfl

theorem remove_window_fit (e : Loaded l a) (srv : Services a d) :
    inside ((buffers a).code .linuxRV) d.actualCall 6 := by
  rw [(remove_pos e srv).1,← buffer_entry e]
  exact inside_offset e.geometry.codeValid (d := 62) (by change 62 + 6 ≤ 174; decide) (by decide)

end Quic.StreamAdvance.RISCV64
