import Proofs.QuicStreamTellRISCV64DataHandle
import Proofs.QuicStreamTellRISCV64PlanData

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

def dataLog (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (x : Segment) (count r : Nat) (rs : RoomLog) (ys : StreamLog) :
    List (Observation (noticeChildren a inner rest).Log) :=
  (((inspectLog a.b x).map Observation.step ++
     decisionLog a .data (actionChildren a (bothChildren a inner rest)) rs) ++
    (planLog a.b x r).map Observation.step) ++
    dataHandleLog a inner rest count (portion r x.data.length) ys

structure PreparedData (l : Load .linuxRV) (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (m : Bytes) (q : Request) (state : Quic.StreamTell.State) (x : Segment)
    (rs : RoomLog) (ys : StreamLog) (s t : RAMMachine) : Prop where
  route : Route engine .linuxRV a.b (noticeChildren a inner rest)
    (dataLog a inner rest x state.count (room q state) rs ys) s t
  active : Active l a t (callOffset NoticeSite.data.handleCall + 4)
  bank : Installed .linuxRV a.b
    (dataField a.b m q state.count (portion (room q state) x.data.length)) (bytes a t)
    (dataSlots (actionRecord a.b state.count) (portion (room q state) x.data.length) (staged a))
  head : HeadReg t (BitVec.ofNat 64 x.block)
  block : BlockReg t (blockPtr a.b x)
  selected : Selected t (portion (room q state) x.data.length)
  record : DataRecord t (actionRecord a.b state.count)
  checked : CheckedRoom a .data rs
  seen : DataSeen a inner state.count (portion (room q state) x.data.length) ys

theorem runData (e : Loaded l a) (z : NoticeImages a inner) (rest : Children RAMMachine)
    (act : Active l a s receivePC)
    (src : Front a.b m state) (queue : state.queue = x :: xs)
    (contiguous : x.offset = state.credit.stream.consumed.toNat)
    (source : RoomSource a.b m q state) (aligned : state.count % 8 = 0)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (handles : HandleData a.b m q) (fits : 40 ≤ room q state) :
    ∃ rs ys t, PreparedData l a inner rest m q state x rs ys s t := by
  obtain ⟨rs,u,check,back,installed,available,head,base,checked⟩ :=
    dataSpace e z.room (actionChildren a (bothChildren a inner rest)) act src queue contiguous source bank
      (by rw [reserve];exact List.mem_cons_self)
      (by simp [staged,saved,sharedOffset] <;> decide)
  have hx : x ∈ state.queue := by rw [queue];exact List.mem_cons_self
  obtain ⟨v,path,next,stored,rel,ptr,n,total⟩ :=
    planData e back fits (source.small e.geometry) installed src hx available head base
  have ready := source.dataReady aligned fits x.data.length
  obtain ⟨ys,t,calls,done,after,h,b,amount,record,seen⟩ :=
    dataHandle e z rest next stored handles ready rel ptr n total
  exact ⟨rs,ys,t,(check.append (.block path (planScope e (src.span x hx) _))).append calls,
    done,after,h,b,amount,record,checked,seen⟩

theorem dataLogSame {other : Invocation} {y : Segment} (rest : Children RAMMachine)
    (count r : Nat) (rs : RoomLog) (ys : StreamLog) (same : a.b = other.b)
    (links : a.calls = other.calls) (blk : x.block = y.block) (len : x.data.length = y.data.length) :
    dataLog a inner rest x count r rs ys = dataLog other inner rest y count r rs ys := by
  unfold dataLog inspectLog gapLog decisionLog queryLog planLog limitLog dataHandleLog
    allocateLog appendLog actionTrace streamLog blockPtr
  rw [same,links,blk,len]
  rfl

theorem DataSeen.same {other : Invocation} {ys zs : StreamLog}
    (left : DataSeen a inner count n ys) (right : DataSeen other inner count n zs)
    (same : a.b = other.b) (links : a.calls = other.calls) : ys = zs := by
  obtain ⟨_,_,one⟩ := left.trace
  obtain ⟨_,_,two⟩ := right.trace
  rw [same] at one
  exact one.pair two same links

end Quic.StreamTell.RISCV64
