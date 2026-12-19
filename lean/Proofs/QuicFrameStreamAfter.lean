import Proofs.QuicFrameStreamInner
import Proofs.QuicFrameStreamReceiver
namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {v : Address} {m n : Bytes}

def AfterCall (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v, OnStreamFrame.Registered.untouched p b.inner v → n v.toNat = m v.toNat

theorem AfterCall.word (h : AfterCall p b m n) (g : Geometry p b)
    (cell : Cell p b v) (above : (b.fp p).toNat ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) cell.fit (w := 1) hi (by decide)
  rw [← pos]
  apply h
  have stack := offset_in g.stack cell.read hi
  refine ⟨fun hit => g.answerApart List.mem_cons_self _ hit stack,
    fun hit => g.stateApart (by simp) _ hit stack,?_⟩
  intro st
  have low := innerBelow g
  have high : (v + BitVec.ofNat 64 i).toNat <
      (b.inner.stackBase p).toNat + OnStreamFrame.Registered.writable p := st.2
  unfold OnStreamFrame.Registered.Buffers.stack at low
  dsimp only at low
  omega


def allowance (n : Nat) (l : PeerStream.Layout) (rx : List Nat) :=
  PeerStream.Registered.loopBudget l 0 + 9*l.count + 512 + (1600 * (2 * rx.length + 3) + 8*n)

theorem allowanceBound {r : Resources b m} {o : Owned r} {h : Header} (x : Staged o h n)
    (g : Geometry p b) :
    PeerStream.Registered.loopBudget o.layout 0 + 9*o.layout.count + 512 +
      SegmentAdd.Registered.fuel (OnStreamFrame.Registered.segmentInput x.owned) ≤
      allowance b.capacity o.layout o.rx := by
  let input := OnStreamFrame.Registered.segmentInput x.owned
  have bounds := (headerBounds g x.parsed).2.2.2.2.2.2
  have extent := r.extent
  have whole : input.request.stop = h.offset + h.count := rfl
  have lo : h.offset ≤ input.request.start := Nat.le_max_left _ _
  have count : input.request.count ≤ b.capacity := by
    unfold SegmentAdd.Request.count
    omega
  unfold allowance
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _) _

structure Answer {r : Resources b m} (o : Owned r) (actual : Bytes) : Prop where
  arena : Outcome o (view actual b.state)
  error : wordAt actual b.output = BitVec.ofNat 64 (expected o).error

end Quic.FrameStream.Registered
