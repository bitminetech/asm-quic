import Proofs.QuicStreamAdvanceRISCV64Widths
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


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


open Quic.RangesRemove.RISCV64 (data callTrace_data)
open Quic.RangesRemove.Registered (permitted)

theorem remove_event_eq (base : Address) (ev : Quic.RangesRemove.RISCV64.Event) :
    removeEvent base ev = ⟨ev.pc,removeWidth base ev.pc, accessList (data ev)⟩ := by
  rcases ev with ⟨pc,_|access⟩
  · rfl
  · cases access <;> rfl

theorem removeAllowed (e : Loaded l a) (srv : Services a d)
    (entry : R.LoadedEntry d ⟨removeContext a d s, inputs a d s⟩)
    (cap : (R.capacity (removeContext a d s)).toNat = 6)
    {t : RAMMachine} (tr : R.Traced (removeContext a d s) (R.callTrace (removeContext a d s)) s t)
    {ev : Quic.RangesRemove.RISCV64.Event} (member : ev ∈ R.callTrace (removeContext a d s)) :
    eventAllowed .linuxRV (buffers a) (removeEvent d.actualEntry ev) := by
  have fixed : (removeContext a d s).base = Remove.linkedEntry .linuxRV := by
    change d.actualEntry = _
    rw [d.entryIdentity,srv.linked.1,d.elfFixed (Or.inr (Or.inr rfl))]
    rfl
  have allowed := callTrace_data d _ entry ev member
  obtain ⟨⟨i,pc,pos,limit⟩,nz⟩ := fetchAndWidth fixed tr member
  have fetched : inside ((buffers a).removal .linuxRV) ev.pc (removeWidth d.actualEntry ev.pc) := by
    have spot : ev.pc = ((buffers a).removal .linuxRV).base + BitVec.ofNat 64 i := by
      change ev.pc = (buffers a).rangesPC .linuxRV + _
      rw [← (remove_pos e srv).2.1]
      exact pc
    have size : ((buffers a).removal .linuxRV).size = 68 := by rfl
    have within := inside_offset e.geometry.removeValid (d := i) (w := removeWidth d.actualEntry ev.pc)
      (by rw [size]; exact limit) pos
    exact (congrArg (fun v => inside ((buffers a).removal .linuxRV) v (removeWidth d.actualEntry ev.pc)) spot).mpr within
  rw [remove_event_eq]
  refine permittedAccess (q := Quic.RangesRemove.RISCV64.registered.publicKey d
    ⟨removeContext a d s, inputs a d s⟩) (stack := false) (data := data ev)
    e.geometry (tableFit a) (list_address a) cap ?_ ?_ fetched nz allowed
  · change inside ((buffers a).stackRead .linuxRV) ((buffers a).sp - 32) 16
    rw [request_addr]
    exact request_fit e
  · intro impossible; contradiction

end Quic.StreamAdvance.RISCV64
