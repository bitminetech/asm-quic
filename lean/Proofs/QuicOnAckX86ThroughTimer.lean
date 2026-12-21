import Proofs.QuicOnAckX86TimerBack
import Proofs.QuicOnAckX86ThroughTidy
import Proofs.QuicOnAckX86PrepareTimer

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


def timerChildren (a : Invocation os) : Children Cpu where
  Log := TimerEvents
  run j s t := j = .timer ∧ timerRaw (a.b.child .timer) (resume a.b .timer) s t
  witness j s t es := j = .timer ∧
    ∃ (l : Load os.profile) (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) (m : Bytes),
      TimerEnv a u ∧ View a.b (bytes s.mem) m ∧ TimerResult h e u m es t

abbrev Trace := CleanupTrace TimerEvents

def rearmLog (a : Invocation os) (es : TimerEvents) : Trace :=
  (prepareTimerLog a.b).map Observation.step ++
    ([Observation.step (callEvent os.profile a.b .timer)] ++
      ([Observation.nested .timer (.inr (.inr (.inr (.inr (.inr (.inr (.inr es)))))))] ++ (endLog os a.b).map Observation.step))

def charge := cleanupCharge (fun es : TimerEvents => es.length)

theorem rearmCost (a : Invocation os) (es : TimerEvents) (limit : es.length ≤ 390) :
    cost charge (rearmLog a es) ≤ 430 := by
  simp only [rearmLog,costAppend,costSteps]
  change 2 + (1 + (es.length + 0 + _)) ≤ _
  simp [endLog,successLog,restoreLog]
  omega

def TimerAccess (a : Invocation os) : Prop :=
  ∃ u : TimerPlacement a.calls, TimerEnv a u ∧ canonical (a.b.child .timer) = true

theorem rearm (e : Loaded l a) (y : GoneEnv a) (env : DetectEnv a)
    (grant : TimerAccess a) (h : Late a q m s 912) :
    ∃ es t, Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a)))))))) (rearmLog a es) s t ∧
      TimerEventsFor a m es ∧ es.length ≤ 390 ∧
      restores a t ∧ t.regs.rax = 0 ∧
      ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
        (bytes t.mem) v.toNat = rearmed a.b m v.toNat := by
  obtain ⟨placement,code,can⟩ := grant
  obtain ⟨w,prep,next,conn,now⟩ := prepareTimer e h
  let start := invoke a.b .timer w
  obtain ⟨edge,c⟩ := launch .timer e next.active next.bank can
  have child : TimerStart a start := by
    exact ⟨c.frame,c.pc,c.link,c.sp,c.live,c.direction,conn,now⟩
  have view := c.bank.view e.geometry
  obtain ⟨es,v,result⟩ := child.checked_timer e placement view (child.enter_timer e code)
  have call : Route engine os.profile a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))))
      [.nested .timer (.inr (.inr (.inr (.inr (.inr (.inr (.inr es)))))))] start v :=
    .call .timer (Call.timer.present os.profile) (congrArg some child.pc) ⟨rfl,result.run.1⟩
      ⟨rfl,l,child,e,placement,m,code,view,result⟩ (fun _ h => SetLossTimer.RFC9002.First.unique result.run.1 h.2)
  obtain ⟨ready,kept⟩ := result.back c.bank next.active.ambient
  obtain ⟨t,last,done,status,same⟩ := finish e ready (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))))
  exact ⟨es,t,.append (.block prep (prepareTimerScope e))
    (.append (.block edge (callScope e .timer)) (.append call last)),
    ⟨l,start,v,child,e,placement,code,view,result⟩,Nat.le_trans result.bound (by decide),
    done,status,by rw [same];exact kept.outside⟩

end Quic.OnAck.X86_64
