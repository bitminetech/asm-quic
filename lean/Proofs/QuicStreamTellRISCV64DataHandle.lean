import Proofs.QuicStreamTellRISCV64SizeData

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

def dataSlots (_record : Address) (n : Nat) (slots : List (Nat × Address)) :=
  sizeSlots n slots

def DataRecord (t : RAMMachine) (record : Address) : Prop :=
  RecordPointer NoticeSite.data.handleSite t record

def dataField (b : Buffers) (m : Bytes) (q : Request) (count n : Nat) :=
  Quic.StreamFree.Registered.written (posted b m 7 count (dataBytes n)) (actionRecord b count+16) q.stream

theorem includeStream (rest : Children RAMMachine) {log : StreamLog}
    (run : Route engine .linuxRV a.b (bothChildren a inner rest)
      (streamLog a inner j (connChildren a rest) log) s t) :
    Route engine .linuxRV a.b (noticeChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr x)) (streamLog a inner j (connChildren a rest) log)) s t := by
  apply run.inject
  intro k log pos
  simp only [streamLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

def dataHandleLog (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) (count n : Nat)
    (log : StreamLog) : List (Observation (noticeChildren a inner rest).Log) :=
  injectLog (β := (noticeChildren a inner rest).Log) Sum.inr
    (allocateLog a .data (bothChildren a inner rest) count (dataBytes n)) ++
  injectLog (β := (noticeChildren a inner rest).Log) (fun x => Sum.inr (Sum.inr x))
    (streamLog a inner .data (connChildren a rest) log)

structure DataSeen (a : Invocation) (inner : Load .linuxRV) (count n : Nat) (log : StreamLog) : Prop where
  action : (actionTrace a NoticeSite.data.index count (dataBytes n)).length ≤
    19 + 4 * (dataBytes n / 8 - 2)
  length : log.length ≤ 31
  trace : ∃ u v, StreamRun a inner NoticeSite.data.index (actionRecord a.b count+16) u v log

theorem dataHandle (e : Loaded l a) (z : NoticeImages a inner) (rest : Children RAMMachine)
    (act : Active l a s (tagPC .data))
    (bank : Installed .linuxRV a.b m (bytes a s) (sizeSlots n (staged a)))
    (src : HandleData a.b m q) (ready : ListReady a.b m count (dataBytes n))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) (base : BlockReg s (blockPtr a.b x))
    (amount : Selected s n) (total : HasWord s 11 (BitVec.ofNat 64 (dataBytes n))) :
    let record := actionRecord a.b count
    ∃ log t, Route engine .linuxRV a.b (noticeChildren a inner rest) (dataHandleLog a inner rest count n log) s t ∧
      Active l a t (callOffset NoticeSite.data.handleCall + 4) ∧
      Installed .linuxRV a.b (dataField a.b m q count n) (bytes a t) (dataSlots record n (staged a)) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧
      Selected t n ∧ DataRecord t record ∧ DataSeen a inner count n log := by
  have g := e.geometry
  have space : ActionSpace .linuxRV (sizeSlots n (staged a)) := by
    simp [ActionSpace,sizeSlots,staged,saved,actionArg,actionOut,sharedOffset] <;> decide
  obtain ⟨v,alloc,next,ptr,held,bound,kBlock,_,kSize,kHead⟩ :=
    allocateNotice (j := .data) e z.action (bothChildren a inner rest) act bank space ready total
  obtain ⟨dst,aligned⟩ := ready.record g
  obtain ⟨field,al⟩ := recordField (d := 16) g dst aligned (by unfold dataBytes;omega) (by decide)
  obtain ⟨log,t,store,done,installed,len,seen,hHead,hBlock,_,hSize,hPtr⟩ :=
    publishStream (j := .data) e z.stream (connChildren a rest) next ptr (src.post g) held field al
  obtain ⟨u,witness⟩ := seen
  exact ⟨log,t,(includeAllocation _ alloc).append (includeStream _ store),done,installed,
    hHead _ (kHead rfl _ head),hBlock _ (kBlock _ base),hSize _ (kSize _ amount),hPtr _ ptr,
    bound,len,u,t,witness⟩

end Quic.StreamTell.RISCV64
