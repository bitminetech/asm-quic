import Proofs.QuicStreamTellARM64SplitBlock
import Proofs.QuicStreamTellCounters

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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

def deliveredLog (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State) (x : Segment)
    (count r : Nat) (rs : RoomLog) (ys : StreamLog) :
    List (Observation (dataChildren a inner rest).Log) :=
  ((dataLog a inner (copyChildren a rest) x count r rs ys ++
    transferLog a inner rest x count (portion r x.data.length)) ++
    (counterLog a.b).map Observation.step) ++ (splitBlockLog a.b x).map Observation.step

def deliveredMemory (b : Buffers) (m : Bytes) (q : Request) (state : Quic.StreamTell.State)
    (x : Segment) :=
  let n := selectedSize q state x
  counters b (dataMemory b m q state.count n x)
    state.credit.stream.consumed state.credit.connection.consumed n

structure Delivered (a : Invocation os) (inner : Load os.profile) (rest : Children Arm64.State)
    (initial m : Bytes) (start : Nat) (q : Request) (state : Quic.StreamTell.State) (x : Segment)
    (rs : RoomLog) (ys : StreamLog) (s t : Arm64.State) : Prop where
  route : Route engine os.profile a.b (dataChildren a inner rest)
    (deliveredLog a inner rest x state.count (room q state) rs ys) s t
  active : Active a t (splitPC (selectedSize q state x) x.data.length)
  bank : Installed os.profile a.b (deliveredMemory a.b m q state x) (bytes t.mem)
    (copySlots a (selectedSize q state x))
  head : HeadReg t (BitVec.ofNat 64 x.block)
  block : BlockReg t (blockPtr a.b x)
  amount : Amount t (selectedSize q state x)
  length : LengthReg t x
  list : PublishedList a.b initial (deliveredMemory a.b m q state x) start q
    (takeData state x (selectedSize q state x))
  checked : CheckedRoom a .data rs
  seen : DataSeen a inner state.count (selectedSize q state x) ys
  bound : (copyEvents a (dataMove a.b state.count x) (selectedSize q state x)).length ≤
    7*selectedSize q state x+9

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog}

theorem PreparedData.deliver (e : Loaded l a) (z : CopyImage a)
    (h : PreparedData a inner (copyChildren a rest) m q state x rs ys s t)
    (lst : PublishedList a.b initial m start q state)
    (front : Front a.b m state) (hx : x ∈ state.queue)
    (consumed : wordAt m (a.b.connection+2144) = state.credit.connection.consumed)
    (enough : 40 ≤ room q state) (positive : 0 < x.data.length) :
    ∃ w, Delivered a inner rest initial m start q state x rs ys s w := by
  have g := e.geometry
  obtain ⟨pos,fit⟩ := selectedBounds enough positive
  have ready := lst.source.dataReady lst.aligned enough x.data.length
  have copied := ready.dataFrame g q x pos
  have span := front.span _ hx
  obtain ⟨u,path,act,bank,h1,b1,n1,out,bound⟩ :=
    h.copy e z lst front hx enough positive
  have src := Installed.start os.profile a.b m
  have cursor := (sameWord g.state (g.streamRead (d := 312) (n := 8) (by decide) (by decide))
    (copied.state g)).trans (front.cursorWord g src)
  have conn := (sameWord g.state (g.connRead (d := 2144) (n := 8) (by decide) (by decide))
    (copied.state g)).trans consumed
  obtain ⟨v,add,next,after,h2,b2,n2⟩ := bump e act bank h1 b1 n1 cursor conn
  have rd := span.field g (d := 16) (by decide)
  have len := (sameWord g.state rd (after.state g)).trans
    ((blockAfterCounters g span _ _ _ (d := 16) (by decide)).trans
      ((sameWord g.state rd (copied.state g)).trans (front.sizeWord g src hx)))
  obtain ⟨w,decidePath,final,same,h3,b3,n3,sz⟩ := splitBlock e next h2 b2 n2 span fit len
  rw [← same] at after
  exact ⟨w,(path.append (.block add (counterScope e))).append (.block decidePath (splitBlockScope e span)),
    final,after,h3,b3,n3,sz,out.counters g _ _ _,h.checked,h.seen,bound⟩

theorem deliveredLogSame {other : Invocation os} {y : Segment}
    (count r : Nat) (rs : RoomLog) (ys : StreamLog) (same : a.b = other.b)
    (links : a.calls = other.calls) (blk : x.block = y.block) (len : x.data.length = y.data.length) :
    deliveredLog a inner rest x count r rs ys = deliveredLog other inner rest y count r rs ys := by
  unfold deliveredLog dataLog inspectLog gapLog decisionLog queryLog planLog limitLog dataHandleLog
    allocateLog appendLog actionTrace streamLog transferLog copyLog copyEvents payload dataMove
    splitBlockLog blockPtr
  rw [same,links,blk,len]
  rfl

end Quic.StreamTell.ARM64
