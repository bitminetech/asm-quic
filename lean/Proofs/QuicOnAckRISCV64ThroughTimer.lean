import Proofs.QuicOnAckRISCV64TimerBack
import Proofs.QuicOnAckRISCV64ThroughTidy
import Proofs.QuicOnAckRISCV64PrepareTimer

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


def timerChildren (a : Invocation) : Children RAMMachine where
  Log := TimerEvents
  run j s t := j = .timer ∧ timerRaw (a.b.child .timer) (resume a.b .timer) s t
  witness j s t es := j = .timer ∧
    ∃ (l : Load .linuxRV) (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement a.calls) (m : Bytes),
      TimerEnv a u ∧ View a.b (bytes a s) m ∧ TimerResult h e u m es t

abbrev Trace := CleanupTrace TimerEvents

def rearmLog (a : Invocation) (es : TimerEvents) : Trace :=
  (prepareTimerLog a.b).map Observation.step ++
    ([Observation.step (callEvent a.b .timer)] ++
      ([Observation.nested .timer (.inr (.inr (.inr (.inr (.inr (.inr (.inr es)))))))] ++ (endLog a.b).map Observation.step))

def charge := cleanupCharge (fun es : TimerEvents => es.length)

theorem rearmCost (a : Invocation) (es : TimerEvents) (limit : es.length ≤ 390) :
    cost charge (rearmLog a es) ≤ 430 := by
  simp only [rearmLog,costAppend,costSteps]
  change 2 + (1 + (es.length + 0 + _)) ≤ _
  simp [endLog,successLog,restoreLog]
  omega

def TimerAccess (a : Invocation) : Prop :=
  ∃ u : TimerPlacement a.calls, TimerEnv a u ∧ (a.b.child .timer).toNat % 4 = 0

theorem rearm {origin : RAMMachine} (e : Loaded l a) (y : GoneEnv a) (env : DetectEnv a)
    (grant : TimerAccess a) (h : Late a q m s 710 l origin) :
    ∃ es t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a)))))))) (rearmLog a es) s t ∧
      TimerEventsFor a m es ∧ es.length ≤ 390 ∧
      restores a t ∧ HasWord t 10 0 ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        (bytes a t) v.toNat = rearmed a.b m v.toNat := by
  obtain ⟨placement,code,can⟩ := grant
  obtain ⟨w,prep,next,conn,now⟩ := prepareTimer e h
  let start := callStep l.actualEntry (callOffset .timer) (a.b.child Call.timer.kind) w
  obtain ⟨edge,c⟩ := launch .timer e next.active next.bank can
  have child : TimerStart a start := by
    have f := c.frame
    change HasWord w 10 a.b.connection at conn
    change HasWord w 11 a.b.clock at now
    refine ⟨⟨f.regs,f.ram,f.retains,fun _ _ prior => prior⟩,?_,next.active.connection.callKeep (by decide),
      c.pc,c.link,c.sp,conn.callKeep (by decide),now.callKeep (by decide)⟩
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact Option.isSome_of_eq_some (show start.regs.get? .x18 = some q.space from next.active.space.callKeep (by decide))
    · exact Option.isSome_of_eq_some (show start.regs.get? .x19 = some a.b.ranges from next.active.ranges.callKeep (by decide))
    · exact Option.isSome_of_eq_some (show start.regs.get? .x20 = some q.count from next.active.count.callKeep (by decide))
  have view := c.bank.view e.geometry
  obtain ⟨es,v,result⟩ := child.checked_timer e placement view (child.enter_timer e code)
  have call : Route engine .linuxRV a.b (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))))
      [.nested .timer (.inr (.inr (.inr (.inr (.inr (.inr (.inr es)))))))] start v :=
    .call .timer (Call.timer.present .linuxRV) child.pc ⟨rfl,result.run.1⟩
      ⟨rfl,l,child,e,placement,m,code,view,result⟩ (fun _ h => SetLossTimer.RFC9002.First.unique result.run.1 h.2)
  obtain ⟨ready,kept⟩ := result.back c.bank
  obtain ⟨t,last,done,status,same⟩ := finishNested e ready (spaceChildren a (recordChildren a (goneChildren y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))))))
  exact ⟨es,t,.append (.block prep (prepareTimerScope e))
    (.append (.block edge (callScope e .timer)) (.append call last)),
    ⟨l,start,v,child,e,placement,code,view,result⟩,Nat.le_trans result.bound (by decide),
    done,status,by rw [same];exact kept.outside⟩

end Quic.OnAck.RISCV64
