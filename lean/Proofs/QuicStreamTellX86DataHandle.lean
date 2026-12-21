import Proofs.QuicStreamTellX86SizeData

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

def dataSlots (record : Address) (n : Nat) (slots : List (Nat × Address)) :=
  pickedSlots .data record (sizeSlots n slots)

def DataRecord (_t : Cpu) (_record : Address) : Prop :=
  True

def dataField (b : Buffers) (m : Bytes) (q : Request) (count n : Nat) :=
  Quic.StreamFree.Registered.written (posted b m 7 count (dataBytes n)) (actionRecord b count+16) q.stream

theorem includeStream (rest : Children Cpu) {log : StreamLog}
    (run : Route engine os.profile a.b (bothChildren a inner rest)
      (streamLog a inner j (connChildren a rest) log) s t) :
    Route engine os.profile a.b (noticeChildren a inner rest)
      (injectLog (fun x => Sum.inr (Sum.inr x)) (streamLog a inner j (connChildren a rest) log)) s t := by
  apply run.inject
  intro k log pos
  simp only [streamLog,List.mem_append,nestedSteps,false_or,List.mem_singleton] at pos
  cases pos
  exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

def dataHandleLog (a : Invocation os) (inner : Load os.profile) (rest : Children Cpu) (count n : Nat)
    (log : StreamLog) : List (Observation (noticeChildren a inner rest).Log) :=
  injectLog (β := (noticeChildren a inner rest).Log) Sum.inr
    (allocateLog a .data (bothChildren a inner rest) count (dataBytes n)) ++
  injectLog (β := (noticeChildren a inner rest).Log) (fun x => Sum.inr (Sum.inr x))
    (streamLog a inner .data (connChildren a rest) log)

structure DataSeen (a : Invocation os) (inner : Load os.profile) (count n : Nat) (log : StreamLog) : Prop where
  action : (actionTrace a NoticeSite.data.index count (dataBytes n)).length ≤
    19 + 4 * (dataBytes n / 8 - 2)
  length : log.length ≤ 31
  trace : ∃ u v, StreamRun a inner NoticeSite.data.index (actionRecord a.b count+16) u v log

theorem dataHandle (e : Loaded l a) (z : NoticeImages a inner) (rest : Children Cpu)
    (act : Active a s (tagPC .data))
    (bank : Installed os.profile a.b m (bytes s.mem) (sizeSlots n (staged a)))
    (src : HandleData a.b m q) (ready : ListReady a.b m count (dataBytes n))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) (base : BlockReg s (blockPtr a.b x))
    (amount : Selected s n) (total : s.regs.rsi = (BitVec.ofNat 64 (dataBytes n))) :
    let record := actionRecord a.b count
    ∃ log t, Route engine os.profile a.b (noticeChildren a inner rest) (dataHandleLog a inner rest count n log) s t ∧
      Active a t (callOffset NoticeSite.data.handleCall + 5) ∧
      Installed os.profile a.b (dataField a.b m q count n) (bytes t.mem) (dataSlots record n (staged a)) ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧
      Selected t n ∧ DataRecord t record ∧ DataSeen a inner count n log := by
  have g := e.geometry
  have space : ActionSpace os.profile (sizeSlots n (staged a)) := by
    cases os <;> simp [ActionSpace,sizeSlots,staged,initialSlots,saved,actionArg,actionOut,sharedOffset] <;> decide
  obtain ⟨v,alloc,next,ptr,held,bound,kBlock,kHead⟩ :=
    allocateNotice (j := .data) e z.action (bothChildren a inner rest) act bank space ready total
      (by intro _;cases os <;> simp [sizeSlots,staged,initialSlots,saved] <;> decide)
  obtain ⟨dst,aligned⟩ := ready.record g
  obtain ⟨field,al⟩ := recordField (d := 16) g dst aligned (by unfold dataBytes;omega) (by decide)
  obtain ⟨log,t,store,done,installed,len,seen,hHead,hBlock⟩ :=
    publishStream (j := .data) e z.stream (connChildren a rest) next ptr (src.post g) held field al
  obtain ⟨u,witness⟩ := seen
  exact ⟨log,t,(includeAllocation _ alloc).append (includeStream _ store),done,installed,
    hHead.trans ((kHead rfl).trans head),hBlock.trans (kBlock.trans base),amount,trivial,
    bound,len,u,t,witness⟩

end Quic.StreamTell.X86_64
