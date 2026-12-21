import Proofs.QuicOnAckRISCV64VisitGrowth
import Proofs.QuicOnAckGrowthRound

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}


variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {v : Address}
variable {origin : RAMMachine}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count i : Nat} {α : Type}

def growthCharge {α : Type} (charge : α → Nat) :=
  detectCharge (Sum.elim (List.length (α := CCAcked.TraceEvent)) charge)

theorem applyCost (charge : α → Nat) (a : Invocation) (v : Address) (log : GrowthLog) :
    cost (growthCharge charge) (applyGrowthLog α a v log) ≤ 32 + log.length := by
  have call : cost (growthCharge charge) (growthRoute α a log) = 1 + log.length := by
    change 1 + (log.length + 0) = _
    rfl
  simp only [applyGrowthLog,costAppend,costSteps,call,clearBatchLog,growthValuesLog,prepareGrowthLog,
    resumeGrowthLog,List.length_cons,List.length_nil]
  omega

theorem visitGrowthCost (charge : α → Nat) (a : Invocation) (ring : Ring) (i : Nat)
    {w : Option GrowthInput} {log : Option GrowthLog} (seen : GrowthSeen a w log) :
    cost (growthCharge charge) (visitGrowthLog α a ring i log) ≤ 900 := by
  have slot : cost (growthCharge charge)
      (growthSlotLog (Sum RecordGone.RISCV64.History (Sum SampleLog (Sum DetectLog (Sum GrowthLog α)))) a) ≤ 32 := by
    unfold growthSlotLog
    simp only [costAppend,costSteps]
    exact of_decide_eq_true rfl
  have test : (growthFlagLog a.b (slotPtr a.b ring i)).length ≤ 8 := of_decide_eq_true rfl
  unfold visitGrowthLog
  rw [costAppend,costAppend,costSteps]
  cases w <;> cases log <;> simp only [GrowthSeen] at seen
  · change _ + (_ + 0) ≤ 900
    exact Nat.le_trans (Nat.add_le_add slot (Nat.add_le_add test (Nat.le_refl 0))) (by decide)
  · rename_i w log
    change _ + (_ + cost _ (applyGrowthLog α a (slotPtr a.b ring i) log)) ≤ 900
    have last := Nat.le_trans (applyCost charge a (slotPtr a.b ring i) log)
      (Nat.add_le_add (Nat.le_refl _) seen.2)
    exact Nat.le_trans (Nat.add_le_add slot (Nat.add_le_add test last)) (by decide)

inductive Grown (α : Type) (a : Invocation) (key : Nat → Option GrowthInput) (ring : Ring) :
    Nat → Nat → GrowthTrace α → Prop where
  | stop {i} : Grown α a key ring i 0 ((growthGuardLog a.b).map Observation.step)
  | step {i n log es} (seen : GrowthSeen a (key i) log) (tail : Grown α a key ring (i+1) n es) :
      Grown α a key ring i (n+1) (visitGrowthLog α a ring i log ++ es)

variable {key key' : Nat → Option GrowthInput}

theorem Grown.bound {es} (charge : α → Nat) (h : Grown α a key ring i count es) :
    cost (growthCharge charge) es ≤ 4 + count * 900 := by
  induction h with
  | stop =>
    rw [costSteps]
    exact of_decide_eq_true rfl
  | @step i n log es seen _ ih =>
    rw [costAppend]
    have := visitGrowthCost charge a ring i seen
    omega

theorem visitGrowthLog_eq {a' : Invocation} (eq : a.b = a'.b)
    (α : Type) (ring : Ring) (i : Nat) (log : Option GrowthLog) :
    visitGrowthLog α a ring i log = visitGrowthLog α a' ring i log := by
  cases log <;> simp only [visitGrowthLog,growthSlotLog,recordRoute,applyGrowthLog,growthRoute,eq]

theorem Grown.equal {a' : Invocation} {es fs} (eq : a.b = a'.b)
    (same : ∀ j, i ≤ j → j < i+count → key j = key' j)
    (left : Grown α a key ring i count es) (right : Grown α a' key' ring i count fs) : es = fs := by
  induction left generalizing fs with
  | stop => cases right;rw [eq]
  | @step i n log es seen _ ih =>
    cases right with
    | @step _ _ log' _ seen' tail =>
      have matchKey : GrowthSeen a' (key' i) log := by
        rw [← same i (by omega) (by omega)]
        cases h : key i <;> cases log <;> simp only [h,GrowthSeen,eq] at seen ⊢ <;> exact seen
      rw [GrowthSeen.equal matchKey seen',visitGrowthLog_eq eq,ih (fun j lo hi => same j (by omega) (by omega)) tail]

end Quic.OnAck.RISCV64
