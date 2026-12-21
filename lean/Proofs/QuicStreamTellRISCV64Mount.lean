import Proofs.QuicStreamTellClosingFacts
import Expected.QuicStreamTellRISCV64AllCalls
import Proofs.QuicStreamTellRISCV64RunNotices
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64Join
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

variable {other : Invocation} {log log' : Registered.Trace}

def creditTrace (a : Invocation) (deps : Dependencies .linuxRV) (q : Request)
    (state : Quic.StreamTell.State) (cr : CreditLog) : Registered.Trace :=
  injectLog embedTail (finishLog a (releaseChildren a deps (noChild RAMMachine)) q state cr)

def releaseTrace (a : Invocation) (deps : Dependencies .linuxRV) (es : ReleaseLog) : Registered.Trace :=
  injectLog (fun x => embedTail (.inr x)) (retirementLog a deps (noChild RAMMachine) es)

theorem mountCredit {cr : CreditLog}
    (run : Route engine .linuxRV a.b (tailCalls a deps)
      (finishLog a (releaseChildren a deps (noChild RAMMachine)) q state cr) s t) :
    Route engine .linuxRV a.b (allCalls a inner deps) (creditTrace a deps q state cr) s t := by
  apply run.inject
  intro j log pos
  simp only [finishLog,updateLog,creditLog,List.mem_append,List.mem_cons,List.not_mem_nil,
    stepNotNested,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem mountRelease {es : ReleaseLog}
    (run : Route engine .linuxRV a.b (releaseChildren a deps (noChild RAMMachine))
      (retirementLog a deps (noChild RAMMachine) es) s t) :
    Route engine .linuxRV a.b (allCalls a inner deps) (releaseTrace a deps es) s t := by
  apply run.inject
  intro j log pos
  simp only [retirementLog,List.mem_append,List.mem_cons,List.not_mem_nil,
    stepNotNested,or_false,false_or] at pos
  rcases pos with h|h <;> cases h
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem creditTraceCost {cr : CreditLog} (seen : CreditSeen a q state cr) (deps : Dependencies .linuxRV) :
    cost Registered.weight (creditTrace a deps q state cr) ≤ 87 := by
  rw [creditTrace,costInject]
  exact finishCost seen (releaseChildren a deps (noChild RAMMachine)) (Sum.elim List.length Empty.elim)

theorem releaseTraceCost (a : Invocation) (deps : Dependencies .linuxRV) (es : ReleaseLog) :
    cost Registered.weight (releaseTrace a deps es) ≤ 30+es.length := by
  have h : (finishOneLog a.b).length ≤ 25 := by
    simp [finishOneLog,oneLog,publishLog,restoreLog]
  have tail (log : List Event) :
      cost Registered.weight (injectLog (fun x : ReleaseLog ⊕ Empty => embedTail (.inr x))
        (log.map Observation.step)) = log.length := by
    rw [costInject,costSteps]
  change 1+(1+(1+(1+(1+(es.length+cost Registered.weight (injectLog
    (fun x : ReleaseLog ⊕ Empty => embedTail (.inr x)) ((finishOneLog a.b).map Observation.step))))))) ≤ _
  rw [tail]
  omega

end Quic.StreamTell.RISCV64
