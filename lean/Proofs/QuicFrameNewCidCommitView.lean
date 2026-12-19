import Proofs.QuicFrameNewCidPromoteView

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamDropRx (readLE_bound readLE_succ readLE_agree)
open Quic.Put24.Contract (Profile)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {b : Buffers} {p : Profile} {m orig : Bytes}


def posted (s : Bytes) (a f q : Nat) :=
  putWord (putWord s (a+216) f) (a+224) q

theorem posted_view (g : Geometry p b) {f q : Nat} (hf : f < 2^64) (hq : q < 2^64) :
    view (saveDecision b m f q) b.state = posted (view m b.state) b.conn f q := by
  unfold saveDecision posted
  rw [saveWord_view g _ _ (by decide) hq,saveWord_view g _ _ (by decide) hf]

theorem posted_place (m : Bytes) (a f q d : Nat) (xs : List UInt8) (le : d+xs.length ≤ a+216) :
    posted (place m d xs) a f q = place (posted m a f q) d xs := by
  simp only [posted,place_word]
  rw [place_comm _ d (a+216) _ _ (.inl le),place_comm _ d (a+224) _ _ (.inl (by omega))]

theorem posted_activate (m : Bytes) (a f q : Nat) :
    posted (activate m a) a f q = activate (posted m a f q) a := by
  simp only [posted,place_word]
  rw [activate_place _ _ _ _ (by omega),activate_place _ _ _ _ (by omega)]

theorem posted_clear (m : Bytes) (a f q : Nat) :
    posted (putWord m (a+192) absent) a f q = putWord (posted m a f q) (a+192) absent := by
  rw [place_word,place_word _ (a+192) absent,posted_place _ _ _ _ _ _ (by rw [octets_length];omega)]

theorem commit_view (g : Geometry p b) (h : Prefix) (small : h.seq < 2^62)
    (ok : Fits h.seq h.prior h.cursor h.size b.stop)
    {f q : Nat} (hf : f < 2^64) (hq : q < 2^64) (act : Action) :
    view (saveDecision b (update b m h act) f q) b.state =
      commit (view m b.state) b.conn (header b m h) f q act := by
  have size : (record (header b m h)).length = 56 := by
    apply record_length
    · rw [header_id g h ok,segment_length]
      exact ok.2.2.2.1
    · rw [header_token g h ok,segment_length]
  rw [posted_view g hf hq]
  cases act with
  | keep => rfl
  | installCurrent =>
    rw [update,installed_view g h _ (by decide) small ok,marked_view g,
      posted_place _ _ _ _ _ _ (by rw [size];omega),posted_activate,activate_place _ _ _ _ (by omega)]
    rfl
  | installSpare =>
    rw [update,installed_view g h _ (by decide) small ok,
      posted_place _ _ _ _ _ _ (by rw [size];omega)]
    rfl
  | promote =>
    rw [update,cleared_view g,promote_view g,marked_view g,activate_spare,posted_clear,
      posted_place _ _ _ _ _ _ (by rw [segment_length];omega),posted_activate,activate_place _ _ _ _ (by omega)]
    rfl
  | promoteAndFill =>
    rw [update,installed_view g h _ (by decide) small ok,promote_view g,marked_view g,activate_spare,
      posted_place _ _ _ _ _ _ (by rw [size];omega),
      posted_place _ _ _ _ _ _ (by rw [segment_length];omega),posted_activate,activate_place _ _ _ _ (by omega)]
    rfl
  | clearSpare =>
    rw [update,cleared_view g,posted_clear]
    rfl

def decisionBound : Decision → Prop
  | .reject code => code < 2^64
  | .accept f q _ => f < 2^64 ∧ q < 2^64

theorem controls_bound (c : Controls) (seq prior : Nat) (hs : seq < 2^62)
    (le : prior ≤ seq) (floor : c.floor < 2^64) (live : c.inUse < 2^64)
    (extra : c.extra < 2^64) (queued : c.queued < 2^64) :
    decisionBound (decideFrame c seq prior) := by
  have f : max c.floor prior < 2^64 := by omega
  have r (id : Nat) (a : Action) (hi : id < 2^64) :
      decisionBound (retire c (max c.floor prior) id a) := by
    unfold retire
    split
    · exact ⟨f,hi⟩
    · exact (show 9 < 2^64 by decide)
  simp only [decideFrame]
  split
  · exact (show 10 < 2^64 by decide)
  split
  · exact r _ _ (by omega)
  split
  · split
    · exact (show 9 < 2^64 by decide)
    split
    · exact r _ _ live
    split <;> exact r _ _ live
  split
  · exact r _ _ extra
  split
  · exact ⟨f,queued⟩
  split
  · exact ⟨f,queued⟩
  · exact (show 9 < 2^64 by decide)

theorem decision_bound (b : Buffers) (m : Bytes) (h : Prefix) (small : h.seq < 2^62)
    (ok : Fits h.seq h.prior h.cursor h.size b.stop)
    (c : Controls) (eq : directory b m = c) :
    decisionBound (decideFrame c h.seq h.prior) := by
  apply controls_bound c h.seq h.prior small ok.1
  · rw [← eq,← floorWord]; exact slot_bound _ _ _
  · rw [← eq,← liveWord]; exact slot_bound _ _ _
  · rw [← eq,← spareWord]; exact slot_bound _ _ _
  · rw [← eq,← queuedWord]; exact slot_bound _ _ _

end Quic.FrameNewCid.Registered
