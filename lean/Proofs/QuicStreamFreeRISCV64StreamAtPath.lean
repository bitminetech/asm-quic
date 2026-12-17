import Proofs.QuicStreamFreeRISCV64StreamAt
import Proofs.QuicStreamAtRV
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def slotObservation (base : Address) (d : Nat) (s : RAMMachine) : Event :=
  ⟨base + BitVec.ofNat 64 d,
    if decide (d % 4 = 0) || !isRVC (Quic.StreamAt.RISCV64.imageHalf d) then 4 else 2,
    if d = 0 then [(.read,reg s .x11,8)]
    else if d = 2 then [(.read,reg s .x10,8)]
    else if d = 14 then [(.write,reg s .x12,8)] else []⟩

theorem slot_one (e : Loaded load a) {u : RAMMachine} {es : List Event}
    {base : Address} (entry : base = a.calls.slot.actualEntry)
    (d : Nat) (small : d < 20) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 d))
    (step : (retireFetched Quic.StreamAt.RISCV64.executeSite).run s = .ok true u)
    (first : d = 0 → check a .slot s) (tail : Runs a es u t) :
    Runs a (slotObservation base d s :: es) s t := by
  subst base
  have align := e.slotAligned
  have modulo : (a.calls.slot.actualEntry + BitVec.ofNat 64 d).toNat % 4 = d % 4 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  refine .cons (part := .slot) pc (e.geometry.site .slot (d := d) small)
    ⟨step,_,pc,?_⟩ ?_ tail
  · change slotObservation a.calls.slot.actualEntry d s =
      lookupEvent Quic.StreamAt.RISCV64.imageHalf 14
        (a.calls.slot.actualEntry + BitVec.ofNat 64 d)
        (a.calls.slot.actualEntry + BitVec.ofNat 64 d - a.calls.slot.actualEntry).toNat s
    rw [site_offset (by omega),lookupEvent,word_aligned_of_toNat,modulo]
    rfl
  · intro atBase
    have eq := Option.some.inj (pc.symm.trans atBase)
    have h := site_offset (base := a.calls.slot.actualEntry) (d := d) (by omega)
    rw [eq,BitVec.sub_self] at h
    exact first h.symm atBase

theorem slot_steps (e : Loaded load a) (c : Quic.StreamAt.RISCV64.Context)
    (entry : c.p.pc = a.calls.slot.actualEntry) (safe : check a .slot c.p.entry) :
    Runs a
      [slotObservation c.p.pc 0 c.p.entry,
       slotObservation c.p.pc 2 (Quic.StreamAt.RISCV64.call1 c.p),
       slotObservation c.p.pc 4 (Quic.StreamAt.RISCV64.call2 c.p),
       slotObservation c.p.pc 8 (Quic.StreamAt.RISCV64.call3 c.p),
       slotObservation c.p.pc 12 (Quic.StreamAt.RISCV64.call4 c.p),
       slotObservation c.p.pc 14 (Quic.StreamAt.RISCV64.call5 c.p),
       slotObservation c.p.pc 16 (Quic.StreamAt.RISCV64.call6 c.p),
       slotObservation c.p.pc 18 (Quic.StreamAt.RISCV64.call7 c.p)]
      c.p.entry (Quic.StreamAt.RISCV64.call8 c.p) := by
  refine slot_one e entry 0 (by decide) ?_ (Quic.StreamAt.RISCV64.step1 c)
    (fun _ => safe) ?_
  · simpa using c.pc
  refine slot_one e entry 2 (by decide) ?_ (Quic.StreamAt.RISCV64.step2 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamAt.RISCV64.call1 Quic.StreamAt.RISCV64.advance
    exact read_put _ _ _
  refine slot_one e entry 4 (by decide) ?_ (Quic.StreamAt.RISCV64.step3 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamAt.RISCV64.call2 Quic.StreamAt.RISCV64.advance
    exact read_put _ _ _
  refine slot_one e entry 8 (by decide) ?_ (Quic.StreamAt.RISCV64.step4 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamAt.RISCV64.call3 Quic.StreamAt.RISCV64.advance
    exact read_put _ _ _
  refine slot_one e entry 12 (by decide) ?_ (Quic.StreamAt.RISCV64.step5 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamAt.RISCV64.call4 Quic.StreamAt.RISCV64.advance
    exact read_put _ _ _
  refine slot_one e entry 14 (by decide) ?_ (Quic.StreamAt.RISCV64.step6 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamAt.RISCV64.call5 Quic.StreamAt.RISCV64.advance
    exact read_put _ _ _
  refine slot_one e entry 16 (by decide) ?_ (Quic.StreamAt.RISCV64.step7 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamAt.RISCV64.call6
    exact read_put _ _ _
  refine slot_one e entry 18 (by decide) ?_ (Quic.StreamAt.RISCV64.step8 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamAt.RISCV64.call7 Quic.StreamAt.RISCV64.advance
    exact read_put _ _ _
  exact .nil _

end Quic.StreamFree.RISCV64
