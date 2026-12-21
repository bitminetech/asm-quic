import Proofs.QuicFrameAckRows
import Proofs.QuicOnAckBatch

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)

open OnAck.Registered (Batch SpaceID Ranges)

def ackAt (p : Profile) := sharedOffset p + 80

def ackWords (p : Profile) (b : Buffers) (q : Request) : Slots :=
  [(ackAt p+24,BitVec.ofNat 64 q.delay),(ackAt p+16,BitVec.ofNat 64 q.ranges.length),
   (ackAt p+8,BitVec.ofNat 64 q.space),(ackAt p,BitVec.ofNat 64 b.conn)]

def recoveryRequest (q : Request) : OnAck.Registered.Request :=
  ⟨BitVec.ofNat 64 q.space,BitVec.ofNat 64 q.ranges.length,BitVec.ofNat 64 q.delay⟩

structure RecoveryLayout (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers) : Prop where
  entry : a.entry = b.child .recovery
  sp : a.sp = childSP p b
  arena : a.arena = b.arena
  extent : a.extent = b.extent
  conn : a.conn = b.conn
  request : a.request = cell p b (ackAt p)
  addr : a.ranges = b.work + 128
  size : a.rangeExtent = 12208

variable {p : Profile} {b : Buffers} {m t : Bytes} {xs ys : Slots}
    {a : OnAck.Registered.Buffers} {q : Request} {d : Batch}
    {loss : DetectLoss.Expected.Input} {size nextPN space used : Nat}

theorem recoveryArgs (layout : RecoveryLayout p b a)
    (bank : Words (b.locals p) t (ackWords p b q ++ xs)) :
    OnAck.Registered.Arguments a t (recoveryRequest q) := by
  have pos (i : Nat) : cell p b (ackAt p) + BitVec.ofNat 64 i =
      cell p b (ackAt p+i) := by rw [cell,cell,BitVec.ofNat_add,BitVec.add_assoc]
  constructor
  · rw [layout.request,layout.conn]
    exact bank.value (ackAt p) _ (by simp [ackWords])
  · rw [layout.request,show (8:Address) = BitVec.ofNat 64 8 from rfl,pos]
    exact bank.value (ackAt p+8) _ (by simp [ackWords,recoveryRequest])
  · rw [layout.request,show (16:Address) = BitVec.ofNat 64 16 from rfl,pos]
    exact bank.value (ackAt p+16) _ (by simp [ackWords,recoveryRequest])
  · rw [layout.request,show (24:Address) = BitVec.ofNat 64 24 from rfl,pos]
    exact bank.value (ackAt p+24) _ (by simp [ackWords,recoveryRequest])

/-- Recovery's persistent and sent-record invariants are supplied by the arena
    owner. The parser supplies all four request words and the full range array. -/
structure RecoveryState (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (m : Bytes) (q : Request) (d : Batch) (loss : DetectLoss.Expected.Input) : Prop where
  request : d.q = recoveryRequest q
  ranges : d.ranges = q.ranges.map Range.receipt
  choose : d.k.call = .choose
  space : d.q.space = d.k.value
  storage : ∀ t : Bytes, (∀ v : Address, b.state.Contains v → t v.toNat = m v.toNat) →
    Ranges a d.q t 0 d.ranges →
    OnAck.Registered.Table a (d.updated a t) d.hist ∧
    OnAck.Registered.SentStorage a d.q d.ranges d.ring d.rows (d.marked a t) ∧
    ∀ u, d.retired a t u → OnAck.Registered.PostStorage p a d.q d.ring loss (d.evidence a t) u

theorem recoveryValid (layout : RecoveryLayout p b a)
    (delivery : Delivered size nextPN space used q)
    (state : RecoveryState p b a m q d loss)
    (h : Working p b m t (ackWords p b q ++ xs) (rows q.ranges.reverse ++ ys)) :
    d.Valid p a t loss := by
  have count : q.ranges.reverse.length = d.q.count.toNat := by
    have cap := delivery.capacity
    change q.ranges.length ≤ 763 at cap
    rw [state.request,List.length_reverse,recoveryRequest]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q.ranges.length < 2^64 by omega)]
  have pairs : Ranges a d.q t 0 d.ranges := by
    have array := published layout.addr layout.size (rs := q.ranges.reverse)
      (fun r hr => delivery.valid r (List.mem_reverse.mp hr)) h.work (.nil count)
    rw [List.reverse_reverse,List.append_nil,← state.ranges] at array
    exact array
  obtain ⟨history,sent,later⟩ := state.storage t h.arena pairs
  exact ⟨state.request.symm ▸ recoveryArgs layout h.bank,
    fun _ => ⟨by rw [layout.size];decide,state.choose,state.space,pairs,history,sent,later⟩⟩

end Quic.FrameAck.Registered
