import Proofs.QuicFrameAckOutput
import Proofs.QuicFrameAckRecoveryLayout
import Proofs.QuicOnAckAccount

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open OnAck.Registered (Batch)

variable {p : Profile} {b : Buffers} {a : OnAck.Registered.Buffers}
  {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input} {m t : Bytes}

/-- The arena owner supplies the persistent recovery invariants only when
    parsing actually yields an ACK. The parser builds the temporary words. -/
def Owner (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (x : Packet) (m : Bytes) (d : Batch) (loss : DetectLoss.Expected.Input) :=
  ∀ n q, x.result = .ack n q → RecoveryState p b a m q d loss

structure Handed (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (m s : Bytes) (q : Request) (d : Batch) (loss : DetectLoss.Expected.Input) : Prop where
  state : ∀ v : Address, b.state.Contains v → s v.toNat = m v.toNat
  words : Words (b.locals p) s (ackWords p b q)
  array : Words b.workspace s (rows q.ranges.reverse)
  request : d.q = recoveryRequest q
  ranges : d.ranges = q.ranges.map Range.receipt
  nonempty : d.q.count ≠ 0
  valid : d.Valid p a s loss

theorem handed {n : Nat} {q : Request} {xs ys : Slots}
    (layout : RecoveryLayout p b a) (g : Geometry p b) (valid : x.Valid b m)
    (owner : Owner p b a x m d loss) (ack : x.result = .ack n q)
    (bank : Working p b m t (ackWords p b q ++ xs) (rows q.ranges.reverse ++ ys)) :
    Handed p b a m t q d loss := by
  have delivered : Delivered x.wire.length x.nextPN.toNat x.q.space.toNat n q := by
    have bound := valid.bounds g
    rw [ack] at bound
    exact bound
  have state := owner n q ack
  refine ⟨bank.arena,(bank.restrict (zs := ackWords p b q)
    (fun _ h => List.mem_append_left _ h)).bank,
    (bank.restrictWork (zs := rows q.ranges.reverse) (fun _ h => List.mem_append_left _ h)).work,
    state.request,state.ranges,?_,recoveryValid layout delivered state bank⟩
  have pos := delivered.nonempty
  have cap := delivered.capacity
  change q.ranges.length ≤ 763 at cap
  rw [state.request,recoveryRequest]
  change BitVec.ofNat 64 q.ranges.length ≠ 0
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change q.ranges.length ≠ 0
  omega

def DeliveredState (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (m t : Bytes) (q : Request) (d : Batch) (loss : DetectLoss.Expected.Input) :=
  ∃ s out, Handed p b a m s q d loss ∧ d.Accounting a s ∧
    d.result a s loss out ∧ d.Commit a s loss out ∧
    ∀ v : Address, b.state.Contains v → t v.toNat = out v.toNat

theorem recoveryCommit {s u out : Bytes} {q : Request} {next : Address}
    (g : Geometry p b) (layout : RecoveryLayout p b a) (geo : OnAck.Registered.Geometry p a)
    (h : Handed p b a m s q d loss) (result : d.result a s loss out)
    (kept : ∀ v : Address, ¬ (a.scratch p).Contains v → u v.toNat = out v.toNat)
    (finish : t = finishBytes b u next 0) :
    DeliveredState p b a m t q d loss := by
  refine ⟨s,out,h,(h.valid.2 h.nonempty).account geo,result,
    OnAck.Registered.Batch.commit h.valid geo result,?_⟩
  intro v hv
  refine (finishState g finish v hv).trans (kept v ?_)
  have sep := (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp)
  exact fun hit => sep v hv (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b)
    (Quic.StreamFree.Registered.submem layout.scratchSub hit))

end Quic.FrameAck.Registered
