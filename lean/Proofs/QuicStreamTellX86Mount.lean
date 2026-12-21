import Proofs.QuicStreamTellClosingFacts
import Expected.QuicStreamTellX86AllCalls
import Proofs.QuicStreamTellX86RunNotices
import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86Join
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

variable {other : Invocation os} {log log' : Registered.Trace}

def creditTrace (a : Invocation os) (deps : Dependencies os.profile) (q : Request)
    (state : Quic.StreamTell.State) (cr : CreditLog) : Registered.Trace :=
  injectLog embedTail (finishLog a (releaseChildren a deps (noChild Cpu)) q state cr)

def releaseTrace (a : Invocation os) (deps : Dependencies os.profile) (es : ReleaseLog) : Registered.Trace :=
  injectLog (fun x => embedTail (.inr x)) (retirementLog a deps (noChild Cpu) es)

theorem mountCredit {cr : CreditLog}
    (run : Route engine os.profile a.b (tailCalls a deps)
      (finishLog a (releaseChildren a deps (noChild Cpu)) q state cr) s t) :
    Route engine os.profile a.b (allCalls a inner deps) (creditTrace a deps q state cr) s t := by
  apply run.inject
  intro j log pos
  simp only [finishLog,updateLog,creditLog,List.mem_append,List.mem_cons,List.not_mem_nil,
    stepNotNested,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem mountRelease {es : ReleaseLog}
    (run : Route engine os.profile a.b (releaseChildren a deps (noChild Cpu))
      (retirementLog a deps (noChild Cpu) es) s t) :
    Route engine os.profile a.b (allCalls a inner deps) (releaseTrace a deps es) s t := by
  apply run.inject
  intro j log pos
  simp only [retirementLog,List.mem_append,List.mem_cons,List.not_mem_nil,
    stepNotNested,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem creditTraceCost {cr : CreditLog} (seen : CreditSeen a q state cr) (deps : Dependencies os.profile) :
    cost Registered.weight (creditTrace a deps q state cr) ≤ 87 := by
  rw [creditTrace,costInject]
  exact finishCost seen (releaseChildren a deps (noChild Cpu)) (Sum.elim List.length Empty.elim)

theorem releaseTraceCost (a : Invocation os) (deps : Dependencies os.profile) (es : ReleaseLog) :
    cost Registered.weight (releaseTrace a deps es) ≤ 30+es.length := by
  have h : (finishOneLog os.profile a.b).length ≤ 25 := by
    simp [finishOneLog,oneLog,publishLog,restoreLog]
  have tail (log : List Event) :
      cost Registered.weight (injectLog (fun x : ReleaseLog ⊕ Empty => embedTail (.inr x))
        (log.map Observation.step)) = log.length := by
    rw [costInject,costSteps]
  change 1+(1+(1+(1+(1+(es.length+cost Registered.weight (injectLog
    (fun x : ReleaseLog ⊕ Empty => embedTail (.inr x)) ((finishOneLog os.profile a.b).map Observation.step))))))) ≤ _
  rw [tail]
  omega

end Quic.StreamTell.X86_64
