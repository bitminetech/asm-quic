import Proofs.QuicConnIndexRV
import Proofs.QuicStreamNewRISCV64ConnIndex

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def connObservation (base : Address) (d : Nat) (s : RAMMachine) : Event :=
  ⟨base + BitVec.ofNat 64 d,
    if decide (d % 4 = 0) || !isRVC (Quic.ConnIndex.RISCV64.imageHalf d) then 4 else 2,
    if d = 0 then [(.read,reg s .x11,8)]
    else if d = 2 then [(.read,reg s .x10,8)]
    else if d = 16 then [(.write,reg s .x12,8)] else []⟩

theorem conn_one (e : Loaded load a) {u : RAMMachine} {es : List Event}
    {base : Address} (entry : base = a.calls.conn.actualEntry)
    (d : Nat) (small : d < 24) (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 d))
    (step : (retireFetched Quic.ConnIndex.RISCV64.executeSite).run s = .ok true u)
    (first : d = 0 → check a .conn s) (tail : Runs a es u t) :
    Runs a (connObservation base d s :: es) s t := by
  subst base
  have align := e.connAligned
  have modulo : (a.calls.conn.actualEntry + BitVec.ofNat 64 d).toNat % 4 = d % 4 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  refine .cons (part := .conn) pc (e.geometry.site .conn (d := d) small)
    ⟨step,_,pc,?_⟩ ?_ tail
  · change connObservation a.calls.conn.actualEntry d s =
      lookupEvent Quic.ConnIndex.RISCV64.imageHalf 16
        (a.calls.conn.actualEntry + BitVec.ofNat 64 d)
        (a.calls.conn.actualEntry + BitVec.ofNat 64 d - a.calls.conn.actualEntry).toNat s
    rw [site_offset (by omega),lookupEvent,word_aligned_of_toNat,modulo]
    rfl
  · intro atBase
    have eq := Option.some.inj (pc.symm.trans atBase)
    have h := site_offset (base := a.calls.conn.actualEntry) (d := d) (by omega)
    rw [eq,BitVec.sub_self] at h
    exact first h.symm atBase

theorem conn_steps (e : Loaded load a) (c : Quic.ConnIndex.RISCV64.Context)
    (entry : c.p.pc = a.calls.conn.actualEntry) (safe : check a .conn c.p.entry) :
    Runs a
      [connObservation c.p.pc 0 c.p.entry,
       connObservation c.p.pc 2 (Quic.ConnIndex.RISCV64.call1 c.p),
       connObservation c.p.pc 4 (Quic.ConnIndex.RISCV64.call2 c.p),
       connObservation c.p.pc 6 (Quic.ConnIndex.RISCV64.call3 c.p),
       connObservation c.p.pc 8 (Quic.ConnIndex.RISCV64.call4 c.p),
       connObservation c.p.pc 10 (Quic.ConnIndex.RISCV64.call5 c.p),
       connObservation c.p.pc 14 (Quic.ConnIndex.RISCV64.call6 c.p),
       connObservation c.p.pc 16 (Quic.ConnIndex.RISCV64.call7 c.p),
       connObservation c.p.pc 18 (Quic.ConnIndex.RISCV64.call8 c.p),
       connObservation c.p.pc 20 (Quic.ConnIndex.RISCV64.call9 c.p)]
      c.p.entry (Quic.ConnIndex.RISCV64.call10 c.p) := by
  refine conn_one e entry 0 (by decide) ?_ (Quic.ConnIndex.RISCV64.step1 c)
    (fun _ => safe) ?_
  · simpa using c.pc
  refine conn_one e entry 2 (by decide) ?_ (Quic.ConnIndex.RISCV64.step2 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call1 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  refine conn_one e entry 4 (by decide) ?_ (Quic.ConnIndex.RISCV64.step3 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call2 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  refine conn_one e entry 6 (by decide) ?_ (Quic.ConnIndex.RISCV64.step4 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call3 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  refine conn_one e entry 8 (by decide) ?_ (Quic.ConnIndex.RISCV64.step5 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call4 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  refine conn_one e entry 10 (by decide) ?_ (Quic.ConnIndex.RISCV64.step6 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call5 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  refine conn_one e entry 14 (by decide) ?_ (Quic.ConnIndex.RISCV64.step7 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call6 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  refine conn_one e entry 16 (by decide) ?_ (Quic.ConnIndex.RISCV64.step8 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call7 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  refine conn_one e entry 18 (by decide) ?_ (Quic.ConnIndex.RISCV64.step9 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call8
    exact read_put _ _ _
  refine conn_one e entry 20 (by decide) ?_ (Quic.ConnIndex.RISCV64.step10 c)
    (fun h => False.elim (by omega)) ?_
  · unfold Quic.ConnIndex.RISCV64.call9 Quic.ConnIndex.RISCV64.advance
    exact read_put _ _ _
  exact .nil _

end Quic.StreamNew.RISCV64
