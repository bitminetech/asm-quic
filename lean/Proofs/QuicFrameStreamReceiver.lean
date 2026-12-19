import Proofs.QuicFrameStreamSnapshot

namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamDropRx (readLE_agree readLE_succ)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {b c : Buffers} {m n x y : Bytes} {r : Resources b m} {q : Resources c n}
  {o : Owned r} {j : Owned q} {h : Header} {p : Profile}


/-- Lay out the three read domains in a mathematical byte sequence.
The request comes from the staged words. The payload and arena come
from entry. This is used only to compare the reference functions. -/
def capture (b : Buffers) (h : Header) (m x : Bytes) : Bytes := fun i =>
  if i < 48 then view x b.inner.request i
  else if i < 48 + (h.skip + h.count) then view m b.packet (h.base+(i-48))
  else view m b.state (i-(48+(h.skip+h.count)))

def packed (b : Buffers) (h : Header) : OnStreamFrame.Registered.Buffers :=
  { b.receiver h with
    data := 48
    peer := { b.inner.peer with request := 0, state := BitVec.ofNat 64 (48+(h.skip+h.count)) } }

theorem packetBound (s : Staged o h x) (g : Geometry p b) :
    48+(h.skip+h.count) < 2^64 := by
  have hi := (headerBounds g s.parsed).2.2.2.2.2.2
  have cap := g.packetCap
  have fits := r.extent
  omega

theorem captureArena (s : Staged o h x) (g : Geometry p b) :
    view (capture b h m x) (packed b h).state = view m b.state := by
  funext i
  have eq : (packed b h).state.toNat = 48+(h.skip+h.count) :=
    Nat.mod_eq_of_lt (packetBound s g)
  change capture b h m x ((packed b h).state.toNat+i) = _
  rw [eq,capture,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem captureData :
    Agree (h.skip+h.count) (view (capture b h m x) (packed b h).data)
      (fun i => view m b.packet (h.base+i)) := by
  intro i hi
  change capture b h m x (48+i) = _
  rw [capture,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

theorem captureRequest (d : Nat) (small : d+8 ≤ 48) :
    readLE (capture b h m x) d 8 = readLE x (b.inner.request.toNat+d) 8 := by
  apply readLE_agree
  intro i hi
  rw [capture,if_pos (by omega),view,Nat.add_assoc]

theorem dataIndependent {l : PeerStream.Layout} {n len : Nat} {arena : Bytes}
    {members rx : List Nat} {id : EthLib.Networking.Quic.Varint} {size : OnStreamFrame.Span}
    (data : Agree len x y) :
    OnStreamFrame.reference n len l arena members id size rx x =
      OnStreamFrame.reference n len l arena members id size rx y := by
  have eq := OnStreamFrame.Registered.boundedSame rfl
    (show PeerStream.Registered.Agree len x y from data)
  unfold OnStreamFrame.reference
  split
  · unfold OnStreamFrame.receive
    rw [eq]
  · rfl

theorem receiverResult (s : Staged o h x) (g : Geometry p b) :
    (OnStreamFrame.Registered.expected s.owned).error = (expected o).error ∧
    Agree b.extent (OnStreamFrame.Registered.expected s.owned).arena (expected o).arena := by
  let a := capture b h m x
  have original := captureArena s g
  have stored := o.valid h s.parsed _ (show Agree b.extent (view m b.state) (view a (packed b h).state)
    from fun i _ => congrFun original.symm i)
  have read := fun i hi => captureRequest (m := m) (b := b) (h := h) (x := x) i hi
  let input : OnStreamFrame.Registered.Resources (packed b h) a :=
    ⟨⟨o.layout,h.id,o.members,
      (read 0 (by decide)).trans (s.owner.trans o.conn),
      (read 8 (by decide)).trans s.query,stored.input⟩,h.size,
     (read 16 (by decide)).trans s.offset,(read 24 (by decide)).trans s.count,
     (read 32 (by decide)).trans s.skip,(read 40 (by decide)).trans s.final,
     s.resources.flag,s.resources.prefixSize,Nat.le_refl _⟩
  let own : OnStreamFrame.Registered.Owned input :=
    ⟨stored.heap,stored.layout,o.rx,stored.existing,stored.absent⟩
  have eq : OnStreamFrame.Registered.SameInput (b.receiver h) (packed b h) x a := by
    refine ⟨rfl,fun i hi => (s.arena i hi).symm.trans (congrFun original.symm i),rfl,?_,?_⟩
    · intro i hi
      exact (s.source i hi).symm.trans
        (captureData (b := b) (x := x) (m := m) (h := h) i hi).symm
    · intro i hi
      change view x b.inner.request i = capture b h m x (0+i)
      rw [Nat.zero_add,capture,if_pos hi]
  obtain ⟨_,err,arena⟩ := OnStreamFrame.Registered.sameResult s.resources input s.owned own eq
  have data : OnStreamFrame.Registered.expected own =
      OnStreamFrame.reference b.extent (h.skip+h.count) o.layout (view m b.state)
        o.members h.id h.size o.rx (fun i => view m b.packet (h.base+i)) := by
    change OnStreamFrame.reference b.extent (h.skip+h.count) o.layout
      (view (capture b h m x) (packed b h).state) o.members h.id h.size o.rx
      (view (capture b h m x) (packed b h).data) = _
    rw [original]
    exact dataIndependent captureData
  have decodedOK := s.parsed
  unfold decoded at decodedOK
  rw [data] at err arena
  rw [expected,reference,decodedOK]
  exact ⟨err,arena⟩

end Quic.FrameStream.Registered
