import Proofs.QuicCertExtsPiece

namespace Quic.CertExts.Registered

open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {orig m q t : Bytes} {input body : Input}
  {base pos : Nat} {st : ScanState} {rows : Directory} {item oid : Der.Header} {ext : Extension}
  {d : Target}

def remembered (b : Buffers) (d : Target) (ext : Extension) (old : Result) :=
  if key ext = hostKey then
    ⟨true,d.stop-ext.value.size-b.start,d.stop-b.start⟩
  else old

theorem Ledger.next (l : Ledger p b orig m input base body pos st rows)
    (h : Piece body pos item oid) (parsed : parseItem (item.value body) = some ext)
    (fresh : key ext ∉ st.seen) (r : Recordable b orig d ext)
    (count : d.count = st.seen.length) (stop : d.stop = b.start+base+item.stop)
    (put : Inserted p b m q d) (change : BelowTable p b q t)
    (ac : Accumulator p b t (remembered b d ext st.result)) :
    Ledger p b orig t input base body item.stop (st.add (item.value body) ext)
      (rows ++ [(d.pos,key ext)]) := by
  have tab := put.table count.symm l.scan.table r.window r.offset r.length r.positive r.width
  have loc := put.locations (l.length.trans count.symm) l.locations (key ext)
  have cap := table_space h.small h.pick parsed l.scan.capacity
  refine ⟨⟨l.scan.bytes,l.scan.fits,h.span.2.1,advance ext st base h.small h.pick l.scan.cursor,
    cap.2.2.1,?_,tab.below change (Nat.le_refl _)⟩,l.consistent.add _ _,?_,change.locations loc⟩
  · rw [l.consistent.result _ _ fresh,l.scan.cursor,(sizes h.small h.pick).1]
    unfold remembered at ac
    have := h.span
    have eq : base+pos+(item.stop-pos) = d.stop-b.start := by omega
    have eq' : d.stop-b.start-ext.value.size = d.stop-ext.value.size-b.start := by omega
    rw [eq,eq'];exact ac
  · simp [ScanState.add,l.keys]

theorem consume_eq (s : ScanState) (body : Input) (item : Der.Header)
    (lim : (item.value body).content.size ≤ 2048) :
    consume s body item =
      match parseItem (item.value body) with
      | none => reject
      | some ext => if key ext ∈ s.seen ∨ allowed ext = false then reject
         else remaining (s.add (item.value body) ext) body item.stop := by
  rw [←parseItem_eq _ lim]
  simp only [consume]
  cases readExtension (item.value body) <;> rfl

end Quic.CertExts.Registered
