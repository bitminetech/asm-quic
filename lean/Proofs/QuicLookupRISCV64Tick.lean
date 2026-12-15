import Proofs.QuicLookupRISCV64Admit
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Inputs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
variable {k : TableKind} {s t : RAMMachine}

open Quic.StreamLoss.RVBody (executeBody Site)
variable {c : Call k}
abbrev setReg := Quic.RISCV64.LinuxRAM.put
theorem retire_mapped (exec : instruction → SailM ExecutionResult) (mapping : LinuxMapping)
    (s after : RAMMachine) (pc next : Address) (site : Site) (inside : site ∈ sites k)
    (atPC : s.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (granules : InitialFetchGranules mapping s pc (halfword k site.offset) (halfword k (site.offset+2)))
    (effect : (exec site.decoded).run (setReg s .nextPC (pc + if isRVC (halfword k site.offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched exec).run s = .ok true (setReg after .PC next) := by
  have fetched := fetch_from_mapping _ _ _ atPC aligned zca (initialFetchGranules_to_fetchGranules granules)
  have decoded := decode_equal k s site inside zca landing
  unfold decode at decoded
  cases c : isRVC (halfword k site.offset)
  · simp only [c,Bool.false_eq_true,if_false] at fetched decoded effect
    exact retire_base exec _ _ _ _ atPC fetched decoded effect atNext
  · simp only [c,if_true] at fetched decoded effect
    exact retire_compressed exec _ _ _ _ atPC fetched decoded effect atNext

theorem alignedCode (c : Call k) {i : Nat} (hi : i ∈ Linked.offsets .linuxRV k) :
    Sail.BitVec.access (atByte c.g.d.b.entry i) 0 = 0#1 := by
  rw [← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  have ok : (Linked.offsets .linuxRV k).all (fun j =>
      decide (Sail.BitVec.access (atByte (Linked.entry .linuxRV k + 0) j) 0 = 0#1)) = true := by
    cases k <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i hi)

def phase (c : Call k) (s : RAMMachine) (i : Nat) :=
  setReg s .nextPC (atByte c.g.d.b.entry i)

theorem tick {i : Nat} {e : Obs}
    (j : Nat) (hj : j < (sites k).length) (off : (sites k)[j].offset = i)
    (site : i ∈ Linked.offsets .linuxRV k)
    (pc : s.regs.get? .PC = some (atByte c.g.d.b.entry i)) (st : stable c.g s)
    (fall : Nat) (inc : i + (if isRVC (halfword k i) then 2 else 4) = fall)
    (dest : Address)
    (obs : observe k (atByte c.g.d.b.entry i) i s = e)
    (rd : ∀ a n, e.2.1 = some (a,n) → inside (frame c.g.d.b) a n)
    (wr : ∀ a n, e.2.2 = some (a,n) → inside (frame c.g.d.b) a n)
    (step : (executeBody (sites k)[j].decoded).run (phase c s fall) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some dest) :
    Route c s [e] (setReg t .PC dest) := by
  subst e
  have grant := c.grants.wrapperFetch _ st i site
  obtain ⟨_,_,_,_,zca,lpad⟩ := c.grants.controls _ st
  refine .one site pc ?_ rd wr
  apply retire_mapped executeBody (mapping c.g s) s t _ _ _ (List.getElem_mem hj) pc
    (alignedCode c site) zca lpad _ _ next
  · rw [off];exact grant
  · rw [off]
    rw [← inc] at step
    unfold phase atByte at step
    unfold atByte
    cases test : isRVC (halfword k i) <;>
      simp only [test,Bool.false_eq_true,if_false,if_true,BitVec.ofNat_add,BitVec.add_assoc] at step ⊢ <;>
      exact step


end Quic.Lookup.RVBody
