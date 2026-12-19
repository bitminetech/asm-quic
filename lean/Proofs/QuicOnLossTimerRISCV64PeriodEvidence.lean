import Proofs.QuicOnLossTimerRISCV64PeriodExecute

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)

def periodResult (a : Invocation) (x : Address) :=
  PTOPeriodUncapped.result (periodWords a.b (original a) x)

structure PeriodEvidence (a : Invocation) (x : Address) (s t : RAMMachine) : Prop where
  status : t.regs.get? .x10 = some (periodResult a x).1

  pc : t.regs.get? .PC = some (a.b.resume .linuxRV 5)
  keeps : ∀ r, PTOPeriodUncapped.RISCV64.Preserved r → t.regs.get? r = s.regs.get? r
  mem : t.mem = match (periodResult a x).2 with
    | some w => (patch s (a.physical (a.b.work .linuxRV + 8)) 8 w).mem
    | none => s.mem

def PeriodLog (a : Invocation) (x : Address) (s : RAMMachine)
    (es : List PTOPeriodUncapped.Event) (t : RAMMachine) : Prop :=

  ∃ (ctx : PTOPeriodUncapped.RISCV64.FullContext)
      (out : PTOPeriodUncapped.RISCV64.OutputRAM ctx)
      (u : PTOPeriodUncapped.RISCV64.BaselineState),
    ctx.p = periodCall a s ∧ ctx.map = mapping a s ∧
    out.physical = a.physical (a.b.work .linuxRV + 8) ∧ t = u.machine ∧
    PeriodReport PTOPeriodUncapped.RISCV64.model
      (periodKey .linuxRV a.b (periodWords a.b (original a) x)) ⟨ctx,out,s⟩ es u

theorem PeriodStart.evidence (h : PeriodStart a x s) (e : Loaded load a)
    (z : PeriodEnv a) (c : Anchored a s) :
    ∃ es t, PeriodLog a x s es t ∧
      periodRaw (a.b.child .period) (a.b.resume .linuxRV 5) s t ∧
      PeriodEvidence a x s t := by

  obtain ⟨ctx,out,es,t,pc,map,physical,r,run⟩ := h.execute e z c
  refine ⟨es,t.machine,⟨ctx,out,t,pc,map,physical,rfl,r⟩,run,?_⟩
  have ret : PTOPeriodUncapped.RISCV64.FullReturn ctx t.machine := r.returned
  obtain ⟨go,status,keep⟩ := ret
  have arg := h.inputs e c pc map
  rw [arg] at status
  rw [pc] at go keep
  refine ⟨status,go,keep,?_⟩
  have meq : (fun m : RAMMachine => t.machine.mem = m.mem) =
      (fun m => PTOPeriodUncapped.RISCV64.storeReference ctx out = m.mem) := r.mem
  have mem := Eq.mp (congrFun meq t.machine) rfl
  unfold PTOPeriodUncapped.RISCV64.storeReference at mem
  rw [arg,physical,pc] at mem
  unfold periodResult
  cases res : (PTOPeriodUncapped.result (periodWords a.b (original a) x)).2 <;>
    rw [res] at mem <;> exact mem.symm

theorem PeriodLog.same {s' t' : RAMMachine} {es fs}
    (r : PeriodLog a x s es t) (r' : PeriodLog a x s' fs t') : es = fs := by

  obtain ⟨_,_,_,_,_,_,_,left⟩ := r
  obtain ⟨_,_,_,_,_,_,_,right⟩ := r'
  exact report_same PTOPeriodUncapped.RISCV64.linux_baseline_equal left right

theorem PeriodLog.size {es} (r : PeriodLog a x s es t) : es.length ≤ 30 := by
  obtain ⟨_,_,_,_,_,_,_,run⟩ := r
  exact run.size

end Quic.OnLossTimer.RISCV64
