import Proofs.QuicStreamTellReservation
import Proofs.QuicStreamTellRISCV64Both
import Proofs.QuicStreamTellRISCV64Opening
import Proofs.QuicStreamTellCosts
import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellRISCV64Allocate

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

variable {kind : Address} {count n : Nat}

variable {inner : Load .linuxRV} {mode : OpenMode}

abbrev noticeChildren (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) :=
  roomChildren a (actionChildren a (bothChildren a inner rest))

theorem includeAllocation (rest : Children RAMMachine) {t : RAMMachine}
    (run : Route engine .linuxRV a.b (actionChildren a rest) (allocateLog a j rest count n) s t) :
    Route engine .linuxRV a.b (roomChildren a (actionChildren a rest))
      (injectLog Sum.inr (allocateLog a j rest count n)) s t := by
  apply run.inject
  intro k log pos
  simp only [allocateLog,appendLog,List.mem_append,nestedSteps,false_or,or_false,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem includeBoth (rest : Children RAMMachine) {t : RAMMachine} {xs : StreamLog} {ys : ConnHandleLog}
    (run : Route engine .linuxRV a.b (bothChildren a inner rest) (bothLog a inner rest xs ys) s t) :
    Route engine .linuxRV a.b (noticeChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr x)) (bothLog a inner rest xs ys)) s t := by
  apply run.inject
  intro k log pos
  simp only [bothLog,streamLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at pos
  rcases pos with h|h
  · cases h
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩
  · obtain ⟨_,hx⟩ := nestedInject h
    simp only [connLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at hx
    cases hx
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

def openingCalls (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) (mode : OpenMode)
    (count : Nat) (rs : RoomLog) (xs : StreamLog) (ys : ConnHandleLog) :
    List (Observation (noticeChildren a inner rest).Log) :=
  (((openingLog a.b mode).map Observation.step ++
      decisionLog a .opened (actionChildren a (bothChildren a inner rest)) rs) ++
    injectLog (β := (noticeChildren a inner rest).Log) Sum.inr
      (allocateLog a .opened (bothChildren a inner rest) count 40)) ++
    injectLog (β := (noticeChildren a inner rest).Log) (fun x => Sum.inr (Sum.inr x))
      (bothLog a inner rest xs ys)

theorem openingHandles (e : Loaded l a) (roomImage : RoomImage a) (image : ActionImage a)
    (streamImage : StreamImage a inner) (connImage : ConnImage a) (rest : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (ok : Opening mode)
    (enough : 40 ≤ room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)) :
    ∃ rs xs ys t, Route engine .linuxRV a.b (noticeChildren a inner rest)
        (openingCalls a inner rest mode (readState a.b (bytes a a.initial) a.queue).count rs xs ys) a.initial t ∧
      Active l a t (callOffset .openConn + 4) ∧ RecordPointer .openConn t (actionRecord a.b (readState a.b (bytes a a.initial) a.queue).count) ∧
      Installed .linuxRV a.b (handleFields a.b (bytes a a.initial) (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue).count) (bytes a t) (staged a) ∧
      CheckedRoom a .opened rs ∧ BothSeen a inner (actionRecord a.b (readState a.b (bytes a a.initial) a.queue).count) xs ys ∧
      (actionTrace a NoticeSite.opened.index (readState a.b (bytes a a.initial) a.queue).count 40).length ≤ 31 := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨rs,u,first,active,bank,checked⟩ := openingDecision e roomImage
    (actionChildren a (bothChildren a inner rest)) h ok
  have ready := (input.source e.geometry).ready input.valid.aligned enough (by decide) (by decide)
  rw [checkedPC,show requiredSpace .opened = 40 from rfl,if_neg (Nat.not_lt.mpr enough)] at active
  have space : ActionSpace .linuxRV (staged a) := by
    simp [ActionSpace,staged,saved,actionArg,actionOut,sharedOffset] <;> decide
  obtain ⟨v,alloc,next,ptr,held,bound,_⟩ := allocateNotice (j := .opened) e image
    (bothChildren a inner rest) active bank space ready (by rfl)
  obtain ⟨dst,aligned⟩ := ready.record e.geometry
  obtain ⟨xs,ys,t,both,done,record,result,seen⟩ := publishBoth e streamImage connImage rest
    next ptr ((input.data e.geometry).post e.geometry) held dst aligned
  exact ⟨rs,xs,ys,t,(first.append (includeAllocation _ alloc)).append (includeBoth _ both),
    done,record,result,checked,seen,bound⟩

end Quic.StreamTell.RISCV64
