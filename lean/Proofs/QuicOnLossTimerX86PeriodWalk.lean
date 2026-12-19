import Proofs.QuicOnLossTimerX86PeriodRecv
import Proofs.QuicOnLossTimerX86Dispatch
import Proofs.QuicOnLossTimerPeriodCases
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

abbrev PeriodEvents := List PTOPeriodUncapped.Event
variable {c : Children Cpu} {pack : PeriodEvents → c.Log}

structure SupportsPeriod (a : Invocation os) (c : Children Cpu)
    (pack : PeriodEvents → c.Log) : Prop where
  raw : ∀ s t, c.run .period s t ↔
    periodRaw (a.b.child .period) (a.b.resume os.profile 5) s t
  witnessed : ∀ x s t log, PeriodLog a x s log t → c.witness .period s t (pack log)

def PeriodEventsFor (a : Invocation os) (q : Space) (es : PeriodEvents) : Prop :=
  ∃ s t, PeriodLog a q.id s es t

theorem PeriodEventsFor.unique {es fs} (h : PeriodEventsFor a q es)
    (k : PeriodEventsFor a q fs) : es = fs := by
  obtain ⟨_,_,l⟩ := h
  obtain ⟨_,_,r⟩ := k
  exact l.same r

def periodReceive (a : Invocation os) (q : Space) :=
  if (periodResult a q.id).2.isSome then periodOKLog a.b else periodOverflowLog a.b

def periodPath (pack : PeriodEvents → c.Log) (a : Invocation os) (q : Space) (es : PeriodEvents) :=
  ((periodSendLog a.b).map Observation.step ++ [.nested .period (pack es)]) ++
    (periodReceive a q).map Observation.step

def probeDuration (a : Invocation os) (q : Space) :=
  narrowedPeriod (timers a.b (original a)).recovery q

theorem receivePeriod {u : Cpu} (e : Loaded load a) (h : PeriodBack a q.id u s) :
    ∃ t, Runs a (periodReceive a q) s t ∧ Scoped os.profile a.b (periodReceive a q) ∧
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
    (ready : Ready a s 230) (index : s.regs.rbp = q.id) :
    ∃ es t, PeriodEventsFor a q es ∧ Walk a c (periodPath (c := c) pack a q es) s t ∧
      ReturnedPeriod a (probeDuration a q) s t := by
  obtain ⟨u,ru,d⟩ := periodSend e env ready index
  obtain ⟨es,v,report,raw,ev⟩ := d.child.evidence e env d.anchor
  obtain ⟨t,rt,scope,ret⟩ := receivePeriod (q := q) e (ev.back e d.child d.anchor)
  have pc : engine.pc u = some (a.b.child .period) := congrArg some d.child.pc
  have call : Walk a c [.nested .period (pack es)] u v :=
    .call .period pc ((links.raw _ _).mpr raw) (links.witnessed _ _ _ _ report)
      (fun _ other => periodRaw_unique raw ((links.raw _ _).mp other))
  exact ⟨es,t,⟨u,v,report⟩,((tracked ru (periodSendScope e)).append call).append (tracked rt scope),
    ret.ready,d.keeps.trans ret.keeps,ret.value,ret.slot.trans d.slot⟩

end Quic.OnLossTimer.X86_64
