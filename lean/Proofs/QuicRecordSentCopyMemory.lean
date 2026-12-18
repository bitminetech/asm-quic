import Proofs.QuicRecordSentCopyFacts

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid)
set_option maxHeartbeats 500000
open Quic.HeapAlloc.Registered (offset_nat offset_in)
variable {p : Profile} {b : Buffers} {x : Input} {orig m n : Bytes}

def Moved (b : Buffers) (x : Input) (m n : Bytes) :=
  ∀ v : Address, n v.toNat =
    if Copy.Inside (b.slot x + 24) x.refBytes v then
      m (Copy.address (b.request + 48) (v.toNat - (b.slot x + 24).toNat)).toNat else m v.toNat

theorem moved {s t : Copy.ByteMemory} (p : Profile)
    (old : ∀ v : Address, m v.toNat = UInt8.ofBitVec (s v))
    (now : ∀ v : Address, n v.toNat = UInt8.ofBitVec (t v))
    (ok : Copy.Copied s t (b.copyBuffers p x).dst (b.copyBuffers p x).src (b.copyBuffers p x).count) :
    Moved b x m n := by
  intro v
  simp only [Buffers.copyBuffers] at ok
  rw [now,ok]
  split <;> exact (old _).symm

theorem inside_hit {r : Region} {v y : Address} {w : Nat}
    (hit : HeapFree.Registered.inside r v w) (h : Copy.Inside v w y) : r.Contains y :=
  submem hit h

theorem address_eq {v : Address} {i n : Nat} (valid : (Region.mk v n).Valid)
    (lt : i < n) : (Copy.address v i).toNat = v.toNat + i :=
  offset_nat valid (d := i) (w := 1) lt (by decide)

theorem Moved.outside (h : Moved b x m n) (grant : CopyGrant p b x.record x.refBytes)
    (v : Address) (away : ¬ b.arena.Contains v) :
    n v.toNat = m v.toNat := by
  rw [h v,if_neg (show ¬ Copy.Inside (b.slot x + 24) x.refBytes v from fun bad => away (inside_hit grant.target bad))]

theorem Moved.result (h : Moved b x m n) (g : Geometry p b)
    (a : Agrees b orig x) (prior : View b m (placed b orig x.header))
    (grant : CopyGrant p b x.record x.refBytes) :
    View b n (placed b orig x.copied) ∧ StackSame p b m n := by
  have evt (v : Address) (hit : b.input.Contains v) :
      m v.toNat = orig v.toNat := (prior _ (.inl hit)).trans (placed_input g hit)
  refine ⟨View.placed_view g (fun v hit =>
    (h.outside grant v (g.eventApart (by simp) v hit)).trans (evt v hit)) ?_,
    stack_same g (fun v hit => h.outside grant v (fun bad => g.stateApart (by simp) v bad hit))⟩
  intro i hi
  have pos : (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat + i :=
    offset_nat g.state (d := i) (w := 1) hi (by decide)
  have dst : (b.slot x + 24).toNat = b.state.toNat + (x.record+24) := grant.dst
  have eq := h (b.state + BitVec.ofNat 64 i)
  have cond : Copy.Inside (b.slot x + 24) x.refBytes (b.state + BitVec.ofNat 64 i) ↔
      x.record + 24 ≤ i ∧ i < x.record + 24 + x.refBytes := by
    unfold Copy.Inside
    omega
  simp only [cond,pos,dst,Nat.add_sub_add_left] at eq
  change n (b.state.toNat + i) = _
  rw [eq,Input.copied]
  split
  · rename_i hit
    let j := i - (x.record + 24)
    have bound : j < x.refBytes := by unfold j; omega
    have inSource : b.input.Contains (Copy.address (b.request+48) j) :=
      offset_in g.event grant.source bound
    have src : (b.request + 48).toNat = b.request.toNat + 48 := grant.src
    have addr : (Copy.address (b.request+48) j).toNat = b.request.toNat + (48+j) := by
      exact (address_eq (v := b.request+48) (n := x.refBytes) (subvalid g.event grant.source) bound).trans
        (by change (b.request+48).toNat + j = _; rw [src,Nat.add_assoc])
    rw [evt _ inSource,addr]
    exact a.request _ (by have := a.valid.refs; unfold Input.refBytes at bound; omega)
  · exact prior.arena g i hi

end Quic.RecordSent.Registered
