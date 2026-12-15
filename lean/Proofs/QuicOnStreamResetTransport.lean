import Proofs.QuicOnStreamResetBounds
import Proofs.QuicStreamResetLocalGeometry

namespace Quic.OnStreamReset
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within disp member)
open Quic.HeapAlloc (Heap Bytes readLE)
open Quic.StreamDrop (viewHeap viewSlot viewChain view_read apply_view receive_view clear_view)
open Quic.StreamResetLocal (flags already updated recordFlags recordCode Outcome retired)
open Quic.StreamResetLocal.Registered (arena streamOf errorOf publicKey)

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

variable {m child actual : Bytes} {n stream code : Nat} {tx rx : List Nat} {h : Heap m n}

theorem flagsMatch (slot : StreamDrop.StreamSlot h stream)
    (view : ∀ i < n, child i = m i) : flags child stream = flags m stream := by
  have bounds : stream + 352 ≤ n := Nat.le_trans slot.beforeHeap
    (Nat.le_trans (Nat.le_add_right _ _) h.containsHeap.2)
  unfold flags
  rw [view_read view (at_ := StreamDrop.flagsField stream) (width := 8)
    (by unfold StreamDrop.flagsField; omega)]

theorem restoreView (slot : StreamDrop.StreamSlot h stream)
    (view : ∀ i < n, child i = m i)
    (out : Outcome (viewHeap h view) stream code tx rx actual) :
    Outcome h stream code tx rx actual := by
  have same := flagsMatch slot view
  have bit : already child stream = already m stream := by unfold already;rw [same]
  constructor
  · obtain ⟨last,run,agree⟩ := out.reference
    unfold StreamResetLocal.Result at run ⊢
    rw [bit] at run
    have first := apply_view view (recordCode stream code)
    by_cases b : already m stream = true
    · rw [if_pos b] at run
      subst last
      exact ⟨_,by rw [if_pos b],fun i hi => (agree i hi).trans (first i hi)⟩
    rw [if_neg b] at run
    have full : ∀ i < n, updated child stream code i = updated m stream code i := by
      unfold updated recordFlags
      rw [same]
      exact apply_view first _
    obtain ⟨ws,mid,path,fit,tail⟩ := run
    rw [if_pos (StreamResetLocal.completed _ _ _)] at tail
    obtain ⟨rs,second,limits⟩ := tail
    obtain ⟨middle,send,matchSend⟩ := StreamResetLocal.send_view full path
    obtain ⟨final,recv,matchRecv⟩ := receive_view (clear_view matchSend stream) second
    refine ⟨final,?_,fun i hi => (agree i hi).trans (matchRecv i hi)⟩
    rw [if_neg b]
    refine ⟨ws,middle,send,fit,?_⟩
    rw [if_pos (StreamResetLocal.completed _ _ _)]
    exact ⟨rs,recv,limits⟩
  · obtain ⟨heap,start,top,held⟩ := out.ownership
    refine ⟨heap,start,top,?_⟩
    unfold retired at held ⊢
    rw [bit] at held
    exact held

variable {p : Profile} {c : Data p}

theorem stale (r : Resources c m) (zero : c.d.v.answer = 0)
    (view : ∀ i < c.d.b.size, arena actual c.buffers i = arena m c.buffers i) : Exact r actual := by
  refine ⟨⟨_,?_,view⟩,fun h => False.elim (h zero)⟩
  unfold Result
  rw [resolution,zero];simp

theorem transfer (r : Resources c m) (live : c.d.v.answer ≠ 0)
    (view : ∀ i < c.d.b.size, arena child c.buffers i = arena m c.buffers i)
    (word : streamOf child c.buffers = c.d.v.answer.toNat)
    (error : errorOf child c.buffers = errorOf m c.buffers) :
    ∃ i : Reset.Input child c.buffers, publicKey i = key r live ∧ i.tx = r.tx ∧ i.rx = r.rx ∧
    ∀ actual, Outcome i.heap (streamOf child c.buffers) (errorOf child c.buffers) i.tx i.rx
      (arena actual c.buffers) → Exact r actual := by
  let input : Reset.Input child c.buffers := by
    refine ⟨viewHeap (r.heap live) view,r.tx,r.rx,?_,?_,?_,r.exclusive⟩
    · rw [word];exact viewSlot view (r.slot live)
    · rw [word];exact viewChain view (r.slot live) (r.send live)
    · rw [word];exact StreamDropRx.viewChain view (r.slot live) (r.pending live)
  refine ⟨input,?_,rfl,rfl,?_⟩
  · unfold publicKey key already
    rw [word,flagsMatch (r.slot live) view]
    rfl
  · intro actual outcome
    rw [word,error] at outcome
    have back : Outcome (r.heap live) c.d.v.answer.toNat (errorOf m c.buffers) r.tx r.rx
        (arena actual c.buffers) := restoreView (r.slot live) view outcome
    refine ⟨?_,fun _ => back⟩
    obtain ⟨final,result,agree⟩ := back.reference
    refine ⟨final,?_,agree⟩
    unfold Result
    rw [resolution,if_neg live]
    exact result

end Quic.OnStreamReset
