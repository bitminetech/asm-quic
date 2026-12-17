import Proofs.QuicStreamFreeRISCV64StreamIndex
import Proofs.QuicStreamIndexRV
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

def indexObservation (base : Address) (d : Nat) (s : RAMMachine) : Event :=
  ⟨base + BitVec.ofNat 64 d,
    if decide (d % 4 = 0) || !isRVC (Quic.StreamIndex.RISCV64.imageHalf d) then 4 else 2,
    if d = 0 then [(.read,reg s .x11,8)]
    else if d = 2 then [(.read,reg s .x10,8)]
    else if d = 20 then [(.write,reg s .x12,8)] else []⟩

theorem index_one (e : Loaded load a) {u : RAMMachine} {es : List Event}
    {base : Address} (entry : base = a.calls.index.actualEntry)
    (d : Nat) (small : d < 28) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 d))
    (step : (retireFetched Quic.StreamIndex.RISCV64.executeSite).run s = .ok true u)
    (first : d = 0 → check a .index s) (tail : Runs a es u t) :
    Runs a (indexObservation base d s :: es) s t := by
  subst base
  have align := e.indexAligned
  have modulo : (a.calls.index.actualEntry + BitVec.ofNat 64 d).toNat % 4 = d % 4 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  refine .cons (part := .index) pc (e.geometry.site .index (d := d) small)
    ⟨step,_,pc,?_⟩ ?_ tail
  · change indexObservation a.calls.index.actualEntry d s =
      lookupEvent Quic.StreamIndex.RISCV64.imageHalf 20
        (a.calls.index.actualEntry + BitVec.ofNat 64 d)
        (a.calls.index.actualEntry + BitVec.ofNat 64 d - a.calls.index.actualEntry).toNat s
    rw [site_offset (by omega),lookupEvent,word_aligned_of_toNat,modulo]
    rfl
  · intro atBase
    have eq := Option.some.inj (pc.symm.trans atBase)
    have h := site_offset (base := a.calls.index.actualEntry) (d := d) (by omega)
    rw [eq,BitVec.sub_self] at h
    exact first h.symm atBase

theorem index_steps (e : Loaded load a) (c : Quic.StreamIndex.RISCV64.Context)
    (entry : c.p.pc = a.calls.index.actualEntry) (safe : check a .index c.p.entry) :
    Runs a
      [indexObservation c.p.pc 0 c.p.entry,
       indexObservation c.p.pc 2 (Quic.StreamIndex.RISCV64.call1 c.p),
       indexObservation c.p.pc 4 (Quic.StreamIndex.RISCV64.call2 c.p),
       indexObservation c.p.pc 6 (Quic.StreamIndex.RISCV64.call3 c.p),
       indexObservation c.p.pc 10 (Quic.StreamIndex.RISCV64.call4 c.p),
       indexObservation c.p.pc 14 (Quic.StreamIndex.RISCV64.call5 c.p),
       indexObservation c.p.pc 18 (Quic.StreamIndex.RISCV64.call6 c.p),
       indexObservation c.p.pc 20 (Quic.StreamIndex.RISCV64.call7 c.p),
       indexObservation c.p.pc 22 (Quic.StreamIndex.RISCV64.call8 c.p),
       indexObservation c.p.pc 24 (Quic.StreamIndex.RISCV64.call9 c.p)]
      c.p.entry (Quic.StreamIndex.RISCV64.call10 c.p) := by
  refine index_one e entry 0 (by decide) ?_ (Quic.StreamIndex.RISCV64.step1 c)
    (fun _ => safe) ?_
  · simpa using c.pc
  refine index_one e entry 2 (by decide) ?_ (Quic.StreamIndex.RISCV64.step2 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call1 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  refine index_one e entry 4 (by decide) ?_ (Quic.StreamIndex.RISCV64.step3 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call2 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  refine index_one e entry 6 (by decide) ?_ (Quic.StreamIndex.RISCV64.step4 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call3 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  refine index_one e entry 10 (by decide) ?_ (Quic.StreamIndex.RISCV64.step5 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call4 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  refine index_one e entry 14 (by decide) ?_ (Quic.StreamIndex.RISCV64.step6 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call5 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  refine index_one e entry 18 (by decide) ?_ (Quic.StreamIndex.RISCV64.step7 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call6 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  refine index_one e entry 20 (by decide) ?_ (Quic.StreamIndex.RISCV64.step8 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call7 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  refine index_one e entry 22 (by decide) ?_ (Quic.StreamIndex.RISCV64.step9 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call8
    exact read_put _ _ _
  refine index_one e entry 24 (by decide) ?_ (Quic.StreamIndex.RISCV64.step10 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.StreamIndex.RISCV64.call9 Quic.StreamIndex.RISCV64.advance
    exact read_put _ _ _
  exact .nil _

end Quic.StreamFree.RISCV64
