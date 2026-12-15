import Proofs.QuicConnDeadlineRISCV64First
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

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

theorem alignedCode (c : Call) {i : Nat} (hi : i ∈ Linked.offsets .linuxRV) :
    Sail.BitVec.access (atByte c.g.d.entry i) 0 = 0#1 := by
  rw [← c.g.d.pc,c.g.d.l.entryIdentity,c.g.d.origin,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  have ok : (Linked.offsets .linuxRV).all (fun j =>
      decide (Sail.BitVec.access (atByte (Linked.entry .linuxRV + 0) j) 0 = 0#1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok i hi)

def phase (c : Call) (s : RAMMachine) (i : Nat) :=
  setReg s .nextPC (atByte c.g.d.entry i)

theorem tick {i : Nat} {e : Obs}
    (j : Nat) (hj : j < (sites).length) (off : (sites)[j].offset = i)
    (site : i ∈ Linked.offsets .linuxRV)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry i)) (st : stable c.g s)
    (fall : Nat) (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dest : Address)
    (obs : observe (atByte c.g.d.entry i) i s = e)
    (rd : ∀ a n, e.2.1 = some (a,n) → c.g.d.readable a n)
    (wr : ∀ a n, e.2.2 = some (a,n) → inside c.g.d.frame a n)
    (step : (executeBody (sites)[j].decoded).run (phase c s fall) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some dest) :
    Route c s [e] (setReg t .PC dest) := by
  subst e
  have grant := c.grants.wrapperFetch _ st i site
  obtain ⟨_,_,_,_,mul,zmmul,zca,lpad⟩ := c.grants.controls _ st
  refine .one site pc ?_ rd wr
  apply retire_mapped executeBody (mapping c.g s) s t _ _ _ (List.getElem_mem hj) pc
    (alignedCode c site) zca mul zmmul lpad _ _ next
  · rw [off];exact grant
  · rw [off]
    rw [← inc] at step
    unfold phase atByte at step
    unfold atByte
    cases test : isRVC (halfword i) <;>
      simp only [test,Bool.false_eq_true,if_false,if_true,BitVec.ofNat_add,BitVec.add_assoc] at step ⊢ <;>
      exact step


end Quic.ConnDeadline.RVBody
