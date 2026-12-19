import Proofs.QuicOnLossTimerRISCV64PeriodRecv
import Proofs.QuicOnLossTimerRISCV64Dispatch
import Proofs.QuicOnLossTimerPeriodCases
import Proofs.QuicOnLossTimerWords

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

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

abbrev PeriodEvents := List PTOPeriodUncapped.Event
variable {c : Children RAMMachine} {pack : PeriodEvents → c.Log}

structure SupportsPeriod (a : Invocation) (c : Children RAMMachine)
    (pack : PeriodEvents → c.Log) : Prop where
  raw : ∀ s t, c.run .period s t ↔
    periodRaw (a.b.child .period) (a.b.resume .linuxRV 5) s t
  witnessed : ∀ x s t log, PeriodLog a x s log t → c.witness .period s t (pack log)

def PeriodEventsFor (a : Invocation) (q : Space) (es : PeriodEvents) : Prop :=
  ∃ s t, PeriodLog a q.id s es t

theorem PeriodEventsFor.unique {es fs} (h : PeriodEventsFor a q es)
    (k : PeriodEventsFor a q fs) : es = fs := by
  obtain ⟨_,_,l⟩ := h
  obtain ⟨_,_,r⟩ := k
  exact l.same r

def periodReceive (a : Invocation) (q : Space) :=
  if (periodResult a q.id).2.isSome then periodOKLog a.b else periodOverflowLog a.b

def periodPath (pack : PeriodEvents → c.Log) (a : Invocation) (q : Space) (es : PeriodEvents) :=
  ((periodSendLog a.b).map Observation.step ++ [.nested .period (pack es)]) ++
    (periodReceive a q).map Observation.step

def probeDuration (a : Invocation) (q : Space) :=
  narrowedPeriod (timers a.b (original a)).recovery q

theorem receivePeriod {u : RAMMachine} (e : Loaded load a) (h : PeriodBack a q.id u s) :
    ∃ t, Runs a (periodReceive a q) s t ∧ Scoped .linuxRV a.b (periodReceive a q) ∧
      ReturnedPeriod a (probeDuration a q) u t := by
  have cases' : periodResult a q.id = (0,some (probeDuration a q)) ∨
      periodResult a q.id = (2,none) ∧ probeDuration a q = unset :=
    periodCases a.b (original a) q
  rcases cases' with ok|⟨bad,top⟩
  · obtain ⟨t,run,ret⟩ := periodOK e h ok
    rw [periodReceive,ok]
    exact ⟨t,run,periodOKScope e,ret⟩
  · obtain ⟨t,run,ret⟩ := periodOverflow e h bad
    rw [periodReceive,bad,top]
    exact ⟨t,run,periodOverflowScope e,ret⟩

theorem callPeriod (e : Loaded load a) (env : PeriodEnv a) (links : SupportsPeriod a c pack)
    (ready : Ready a s 170) (index : HasWord s 18 (q.id)) :
    ∃ es t, PeriodEventsFor a q es ∧ Walk a c (periodPath (c := c) pack a q es) s t ∧
      ReturnedPeriod a (probeDuration a q) s t := by
  obtain ⟨u,ru,d⟩ := periodSend e ready index
  obtain ⟨es,v,report,raw,ev⟩ := d.child.evidence e env d.anchor
  obtain ⟨t,rt,scope,ret⟩ := receivePeriod (q := q) e (ev.back e d.child d.anchor)
  have pc : engine.pc u = some (a.b.child .period) := d.child.pc
  have call : Walk a c [.nested .period (pack es)] u v :=
    .call .period pc ((links.raw _ _).mpr raw) (links.witnessed _ _ _ _ report)
      (fun _ other => periodRaw_unique raw ((links.raw _ _).mp other))
  exact ⟨es,t,⟨u,v,report⟩,((tracked ru (periodSendScope e)).append call).append (tracked rt scope),
    ret.ready,d.keeps.trans ret.keeps,ret.value⟩

end Quic.OnLossTimer.RISCV64
