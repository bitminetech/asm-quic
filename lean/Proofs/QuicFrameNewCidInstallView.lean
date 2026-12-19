import Proofs.QuicFrameNewCidCopyView

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamDropRx (readLE_bound readLE_succ readLE_agree)
open Quic.Put24.Contract (Profile)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {b : Buffers} {p : Profile} {m orig : Bytes}


theorem padded_view (g : Geometry p b) (h : Prefix) (off : Nat) (ho : off+56 ≤ 2520)
    (small : h.seq < 2^62) (len : h.size ≤ 20) :
    view (padded b m off h) b.state =
      place (place (place (view m b.state) (b.conn+off) (octets h.size))
        (b.conn+off+8) (List.replicate 24 0)) (b.conn+off+32) (octets h.seq) := by
  simp only [padded]
  rw [saveWord_view g _ _ (by omega) (by omega),
      saveWord_view g _ _ (by omega) (by decide),saveWord_view g _ _ (by omega) (by decide),
      saveWord_view g _ _ (by omega) (by decide),saveWord_view g _ _ (by omega) (by omega)]
  have z : List.replicate 24 (0 : UInt8) = (List.replicate 8 0 ++ List.replicate 8 0) ++
      List.replicate 8 0 := by decide
  simp only [place_word,octets_zero,z,place_append,List.length_append,List.length_replicate,
    Nat.add_zero,Nat.add_assoc,show 8+8 = 16 by decide,show 8+16 = 24 by decide]

theorem place_record (m : Bytes) (a : Nat) (h : Header) (le : h.cid.length ≤ 20) :
    place m a (record h) =
      place (place (place (place (place m a (octets h.cid.length)) (a+8) (List.replicate 24 0))
        (a+32) (octets h.seq)) (a+8) h.cid) (a+40) h.token := by
  have off : (a+8)+h.cid.length ≤ a+32 := by omega
  rw [place_comm _ (a+32) (a+8) _ _ (.inr off),place_zeros _ _ _ _ (by omega)]
  change place m a ((((octets h.cid.length ++ h.cid) ++ List.replicate (24-h.cid.length) 0)
    ++ octets h.seq) ++ h.token) = _
  simp only [place_append,List.length_append,octets_length,List.length_replicate]
  rw [show a + (8 + h.cid.length) = a+8+h.cid.length by omega,
    show a + (8 + h.cid.length + (24-h.cid.length)) = a+32 by omega,
    show a + (8 + h.cid.length + (24-h.cid.length) + 8) = a+40 by omega]

theorem record_length (h : Header) (le : h.cid.length ≤ 20) (tok : h.token.length = 16) :
    (record h).length = 56 := by
  simp [record,tok]
  omega

theorem installed_view (g : Geometry p b) (h : Prefix) (off : Nat) (ho : off+56 ≤ 2520)
    (small : h.seq < 2^62) (ok : Fits h.seq h.prior h.cursor h.size b.stop) :
    view (installed b orig m h off) b.state =
      place (view m b.state) (b.conn+off) (record (header b orig h)) := by
  have hi := ok
  unfold Fits at hi
  have le : (header b orig h).cid.length ≤ 20 := by rw [header_id g h ok,segment_length];omega
  simp only [installed]
  rw [copied_view g _ _ _ (by omega) (by omega),copied_view g _ _ _ (by omega) (by omega),
    padded_view g h off ho small (by omega),place_record _ _ _ le,header_id g h ok,
    header_token g h ok,segment_length]
  simp only [header,payload,Nat.add_assoc]

end Quic.FrameNewCid.Registered
