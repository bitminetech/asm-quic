import Proofs.QuicCertExtsLedger

namespace Quic.CertExts.Registered

open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {orig m q t : Bytes} {input body : Input}
  {base pos : Nat} {st : ScanState} {rows : Directory} {item oid : Der.Header} {ext : Extension}

def selectKey (item oid : Der.Header) (body : Input) :=
  oid.value (item.value body).content

def targetAt (b : Buffers) (base : Nat) (body : Input) (st : ScanState) (item oid : Der.Header) : Target :=
  let o := selectKey item oid body
  ⟨b.start+base+item.start+oid.start,o.content.size,b.start+base+item.stop,st.seen.length,
    packed o.content.data.toList⟩

structure Piece (body : Input) (pos : Nat) (item oid : Der.Header) : Prop where
  small : body.size ≤ 2048
  pick : next body pos = some item
  tag : item.tag = 0x30
  take : next (item.value body).content 0 = some oid

theorem Piece.size (h : Piece body pos item oid) :
    (item.value body).content.size ≤ 2048 := by
  have := h.small
  have := next_bounds h.small h.pick
  rw [(sizes h.small h.pick).2];omega

theorem Piece.parse (h : Piece body pos item oid) :
    parseItem (item.value body) =
      afterOID (selectKey item oid body) (item.value body).content oid.stop := by
  have tag : (item.value body).tag = 0x30 := h.tag
  rw [parseItem,if_pos tag,h.take];rfl

theorem Piece.span (h : Piece body pos item oid) :
    (selectKey item oid body).content.size ≤ item.stop - pos ∧
      item.stop ≤ body.size ∧ pos + 2 ≤ item.stop := by
  have := next_bounds h.small h.pick
  have := next_bounds h.size h.take
  have := sizes h.small h.pick
  have := sizes h.size h.take
  unfold selectKey;omega

theorem Piece.cursor (h : Piece body pos item oid) (b : Buffers) (base : Nat) (st : ScanState) :
    let d := targetAt b base body st item oid
    d.pos+d.width = b.start+base+item.start+oid.stop ∧
    b.start+base+item.start+(item.value body).content.size = d.stop := by
  have := next_bounds h.small h.pick
  have := next_bounds h.size h.take
  have := sizes h.small h.pick
  have := sizes h.size h.take
  simp only [targetAt,selectKey];omega

theorem Piece.window (h : Piece body pos item oid)
    (scan : Scan p b orig m input base body pos st) :
    Window b orig (targetAt b base body st item oid).pos (selectKey item oid body).content :=
  (scan.bytes.value h.small h.pick).value h.size h.take

theorem Ledger.cap (l : Ledger p b orig m input base body pos st rows) (lim : body.size ≤ 2048) :
    st.seen.length ≤ 292 := by
  have := l.scan.position
  have := l.scan.capacity
  omega

structure Recordable (b : Buffers) (orig : Bytes) (d : Target) (ext : Extension) : Prop where
  window : Window b orig d.pos ⟨(key ext).toArray⟩
  length : (key ext).length = d.width
  bits : packed (key ext) = d.suffix
  positive : 0 < d.width
  width : d.width ≤ 2048
  cap : d.count < 292
  offset : d.pos < 2056
  start : b.start < d.stop-ext.value.size
  fit : d.stop < 2^64

theorem Recordable.series {d : Target} (r : Recordable b orig d ext) :
    Series b orig d.pos (key ext) := by simpa using r.window.series

theorem Piece.recordable (h : Piece body pos item oid)
    (src : Source b orig input) (scan : Scan p b orig m input base body pos st)
    (parsed : parseItem (item.value body) = some ext) :
    Recordable b orig (targetAt b base body st item oid) ext := by
  have cap := table_space h.small h.pick parsed scan.capacity
  have rest := h.parse.symm.trans parsed
  have eq := afterKey rest
  have := after_size h.size rest
  have := h.span
  have := h.small
  have := h.cursor b base st
  have := scan.fits
  have := src.limit
  have := src.skip
  have := next_bounds h.size h.take
  constructor
  · unfold key;rw [eq,Array.toArray_toList];exact h.window scan
  · unfold key;rw [eq,Array.length_toList];rfl
  · unfold key;rw [eq];rfl
  · exact (after_size h.size rest).1
  · exact Nat.le_trans h.span.1 (by omega)
  · exact cap.1
  · simp only [targetAt] at *;omega
  · simp only [targetAt];omega
  · simp only [targetAt];omega

end Quic.CertExts.Registered
