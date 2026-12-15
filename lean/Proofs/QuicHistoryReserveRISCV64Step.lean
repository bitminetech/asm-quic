import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Frame
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

abbrev setReg := Quic.RISCV64.LinuxRAM.put

theorem retire_mapped (exec : instruction → SailM ExecutionResult) (mapping : LinuxMapping)
    (s after : RAMMachine) (pc next : Address) (site : Site) (inside : site ∈ sites)
    (atPC : s.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (mul : (currentlyEnabled .Ext_M).run s = .ok true s)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (granules : InitialFetchGranules mapping s pc (halfword site.offset) (halfword (site.offset+2)))
    (effect : (exec site.decoded).run (setReg s .nextPC (pc + if isRVC (halfword site.offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched exec).run s = .ok true (setReg after .PC next) := by
  have fetched := fetch_from_mapping _ _ _ atPC aligned zca (initialFetchGranules_to_fetchGranules granules)
  have decoded := decode_equal s site inside zca mul zmmul landing
  unfold decode at decoded
  cases c : isRVC (halfword site.offset)
  · simp only [c,Bool.false_eq_true,if_false] at fetched decoded effect
    exact retire_base exec _ _ _ _ atPC fetched decoded effect atNext
  · simp only [c,if_true] at fetched decoded effect
    exact retire_compressed exec _ _ _ _ atPC fetched decoded effect atNext

theorem alignedCode (c : Call) {i : Nat} (hi : i ∈ Linked.rvOffsets) :
    Sail.BitVec.access (Offset c.g.d.b.entry i) 0 = 0#1 := by
  have h := c.loaded.entry.loaded
  rw [← h.pc,c.g.d.load.entryIdentity,h.origin,c.g.d.load.elfFixed (Or.inr (Or.inr rfl))]
  have ok : Linked.rvOffsets.all (fun j =>
      decide (Sail.BitVec.access (Offset (entry .linuxRV + 0) j) 0 = 0#1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i hi)

def phase (c : Call) (s : RAMMachine) (i : Nat) :=
  setReg s .nextPC (Offset c.g.d.b.entry i)

theorem tick {i : Nat} {e : HeapFree.Registered.Event}
    (j : Nat) (hj : j < sites.length) (off : sites[j].offset = i)
    (site : i ∈ Linked.rvOffsets)
    (pc : s.regs.get? .PC = some (Offset c.g.d.b.entry i)) (st : stable c.g s)
    (fall : Nat) (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dest : Address)
    (obs : observe (Offset c.g.d.b.entry i) i s = e) (safe : Safe c.g.d.b e)
    (step : (executeBody sites[j].decoded).run (phase c s fall) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some dest) :
    Route c s [.caller e] (setReg t .PC dest) := by
  subst e
  have grant := c.loaded.wrapperFetch _ st i site
  obtain ⟨_,zca,lpad,mul,zmmul⟩ := c.loaded.live _ st
  refine .one site pc ?_ safe
  apply retire_mapped executeBody (mapping c.g s) s t _ _ _ (List.getElem_mem hj) pc
    (alignedCode c site) zca mul zmmul lpad _ _ next
  · rw [off];exact grant
  · rw [off]
    rw [← inc] at step
    unfold phase Offset at step
    unfold Offset
    cases test : isRVC (halfword i) <;>
      simp only [test,Bool.false_eq_true,if_false,if_true,BitVec.ofNat_add,BitVec.add_assoc] at step ⊢ <;>
      exact step

theorem Route.cons {head : Event} {tail} (step : Route c s [head] u) (after : Route c u tail t) :
    Route c s (head::tail) t := .append step after

end Quic.HistoryReserve.RVBody
