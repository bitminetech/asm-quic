import Expected.QuicOnLossTimerRISCV64PeriodRaw
import Proofs.QuicOnLossTimerPeriodTrace
import Proofs.QuicOnLossTimerRISCV64PeriodGrant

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

theorem periodResume (e : Loaded load a) :
    a.b.resume .linuxRV 5 = a.b.child .period + 5144 := by
  have dst := destination e.link e.located e.incoming.1 5
  have kind : (callSite .linuxRV 5).kind = .period := by rfl
  rw [kind] at dst
  have off : BitVec.ofNat 64 (callOffset .linuxRV 5 + Quic.Put24.Contract.Profile.callLength .linuxRV) =
      (callSite .linuxRV 5).entry - (linkMap .linuxRV).entry + 5144 := by
    rfl
  rw [Buffers.resume,dst,off,BitVec.add_assoc]

theorem periodTraceBefore (c : PTOPeriodUncapped.RISCV64.FullContext) :
    BeforeReturn (c.p.base + 5144) (PTOPeriodUncapped.RISCV64.fullTrace c) := by
  simp only [PTOPeriodUncapped.RISCV64.fullTrace,
    PTOPeriodUncapped.RISCV64.expectedTrace,
    PTOPeriodUncapped.RISCV64.varianceTrace,
    PTOPeriodUncapped.RISCV64.remainingTrace,
    PTOPeriodUncapped.RISCV64.firstTrace,
    PTOPeriodUncapped.RISCV64.floorTrace,
    PTOPeriodUncapped.RISCV64.smoothTrace,
    PTOPeriodUncapped.RISCV64.failTrace,
    PTOPeriodUncapped.RISCV64.routeTrace,
    PTOPeriodUncapped.RISCV64.delayTrace,
    PTOPeriodUncapped.RISCV64.countTrace,
    PTOPeriodUncapped.RISCV64.shiftTrace,
    PTOPeriodUncapped.RISCV64.successTrace,
    PTOPeriodUncapped.RISCV64.pureEvent,
    PTOPeriodUncapped.RISCV64.relativeAddress,
    List.map_cons,List.map_nil,beforeMapIf,beforeAppend,beforeCons,beforeNil,beforeIf,
    beforeOffset,ite_self,and_true,true_and,ne_eq,reduceCtorEq,BitVec.ofNat_eq_ofNat,
    Nat.reduceMul,BitVec.reduceEq,not_false_eq_true]

theorem observedPeriodPC {base : Address} {head : PTOPeriodUncapped.Event}
    (obs : PTOPeriodUncapped.RISCV64.observeFull base s = some head) :
    s.regs.get? .PC = some head.1 := by
  unfold PTOPeriodUncapped.RISCV64.observeFull at obs
  cases pc : s.regs.get? .PC with
  | none => simp [pc] at obs
  | some v =>
    simp [pc] at obs
    split at obs <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at obs
    all_goals first
      | (obtain ⟨_, _, rfl⟩ := obs; rfl)
      | (subst head; rfl)

theorem periodUnique {base ret : Address} {u : RAMMachine}
    {es fs : List PTOPeriodUncapped.Event}
    (left : PTOPeriodUncapped.RISCV64.FetchedFull base s es t)
    (right : PTOPeriodUncapped.RISCV64.FetchedFull base s fs u)
    (a : t.regs.get? .PC = some ret) (b : u.regs.get? .PC = some ret)
    (pre : BeforeReturn ret es) (pre' : BeforeReturn ret fs) : t = u ∧ es = fs := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next obs _ _ =>
      exact False.elim ((beforeCons.mp pre').1 (Option.some.inj ((observedPeriodPC obs).symm.trans a)))
  | next obs op _ ih =>
    cases right with
    | done =>
      exact False.elim ((beforeCons.mp pre).1 (Option.some.inj ((observedPeriodPC obs).symm.trans b)))
    | next obs' other tail =>
      cases Option.some.inj (obs.symm.trans obs')
      cases op.symm.trans other
      obtain ⟨rfl,rfl⟩ := ih tail a b (beforeCons.mp pre).2 (beforeCons.mp pre').2
      exact ⟨rfl,rfl⟩

theorem periodRaw_unique {base ret : Address} {u : RAMMachine}
    (left : periodRaw base ret s t) (right : periodRaw base ret s u) : t = u := by
  obtain ⟨_,a,b,c⟩ := left
  obtain ⟨_,d,e,f⟩ := right
  exact (periodUnique a d b e c f).1

end Quic.OnLossTimer.RISCV64
