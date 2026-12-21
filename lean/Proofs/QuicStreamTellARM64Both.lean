import Proofs.QuicStreamTellOpenRecord
import Proofs.QuicStreamTellARM64PublishStream
import Proofs.QuicStreamTellARM64PublishConn
import Proofs.QuicStreamTellARM64StreamPair


namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {record : Address} {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {inner : Load os.profile}


abbrev bothChildren (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) :=
  streamChildren a inner (connChildren a rest)

def bothLog (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (xs : StreamLog) (ys : ConnHandleLog) :
    List (Observation (bothChildren a inner rest).Log) :=
  streamLog a inner .opened (connChildren a rest) xs ++ injectLog (β := (streamChildren a inner (connChildren a rest)).Log) Sum.inr (connLog a rest ys)

structure BothSeen (a : Invocation os) (inner : Load os.profile) (record : Address)
    (xs : StreamLog) (ys : ConnHandleLog) : Prop where
  stream : ∃ u v, StreamRun a inner NoticeSite.opened.index (record+16) u v xs
  conn : ∃ u v, ConnSeen a (record+24) u v ys
  lengths : xs.length ≤ 31 ∧ ys.length ≤ 13

theorem BothSeen.pair {other : Invocation os} {xs us : StreamLog} {ys vs : ConnHandleLog}
    (one : BothSeen a inner record xs ys) (two : BothSeen other inner record us vs)
    (same : a.b = other.b) (links : a.calls = other.calls) : xs = us ∧ ys = vs := by
  obtain ⟨_,_,sc⟩ := one.stream
  obtain ⟨_,_,sc'⟩ := two.stream
  obtain ⟨_,_,cc⟩ := one.conn
  obtain ⟨_,_,cc'⟩ := two.conn
  exact ⟨sc.pair sc' same links,cc.pair cc' same links⟩

theorem publishBoth (e : Loaded l a) (z : StreamImage a inner) (c : ConnImage a) (rest : Children Arm64.State)
    (act : Active a s (handleStart .openStream)) (ptr : RecordPointer .openStream s record)
    (source : HandleData a.b m q) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (dst : inside a.b.list record 40) (aligned : record.toNat % 8 = 0) :
    ∃ xs ys t, Route engine os.profile a.b (bothChildren a inner rest) (bothLog a inner rest xs ys) s t ∧
      Active a t (callOffset .openConn + 4) ∧ RecordPointer .openConn t record ∧
      Installed os.profile a.b (openedHandles m record q) (bytes t.mem) slots ∧
      BothSeen a inner record xs ys := by
  obtain ⟨field,ok⟩ := recordField (d := 16) e.geometry dst aligned (by decide) (by decide)
  obtain ⟨next,ok'⟩ := recordField (d := 24) e.geometry dst aligned (by decide) (by decide)
  obtain ⟨xs,v,first,live,state',short,⟨u,run⟩,kept,_⟩ :=
    publishStream (j := .opened) (record := record) e z (connChildren a rest)
      act ptr source bank field ok
  obtain ⟨ys,t,second,done,addr,output,bound,w,seen⟩ := publishConn (record := record)
    e c rest live (kept.trans ptr)
    (source.writeList e.geometry field q.stream) state' next ok'
  refine ⟨xs,ys,t,?_,done,addr,output,⟨⟨u,v,run⟩,⟨w,t,seen⟩,short,bound⟩⟩
  unfold bothLog
  apply first.append
  apply second.inject (d := bothChildren a inner rest) Sum.inr
  intro k log pos
  simp only [connLog,List.mem_append,List.mem_map,List.mem_singleton] at pos
  rcases pos with ⟨_,_,h⟩ | h
  · cases h
  · cases h
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩

theorem BothSeen.costBound {xs : StreamLog} {ys : ConnHandleLog}
    (seen : BothSeen a inner record xs ys) (rest : Children Arm64.State) (count : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length count))
      (bothLog a inner rest xs ys) ≤ 52 := by
  change 1+(1+(1+(1+(xs.length+(1+(1+(1+(1+(ys.length+0))))))))) ≤ 52
  have h := seen.lengths
  omega

end Quic.StreamTell.ARM64
