import Expected.QuicStreamOutLinked
import Expected.QuicElicitContract
import Expected.QuicMayElicitLinked
import Expected.QuicStreamFrameLinked
import Expected.QuicRangesRemoveBaseline
import Expected.QuicVputContract
import Proofs.QuicTPReadLinked

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

open TPRead.Registered (edgeOK relocated)

def window (p : Profile) (e : Edge) : Bool :=
  let off := e.site.toNat - (linkMap p).entry.toNat
  let start := off - e.setup.length
  let finish := off + e.call.length
  let span := e.setup ++ e.call ++ e.resume
  decide ((linkMap p).entry.toNat + e.setup.length ≤ e.site.toNat) &&
    (sites p).contains start && (sites p).contains off && (sites p).contains finish &&
    (sites p).contains (finish + e.resume.length) &&
    ((image p).drop start).take span.length == span

def matchesChild (p : Profile) (c : Child) : Bool :=
  match c.kind with
  | .admission => c.entry == (MayElicit.coordinates p).gate
  | .varint =>
    (Vput.Registered.incoming p).any fun s =>
      c.entry.toNat + s.offset == c.edge.site.toNat &&
        s.call == c.edge.call && s.continuation == c.edge.resume
  | .index =>
    c.entry == StreamIndex.Registered.linkedEntry p &&
      (StreamIndex.Registered.incoming p).any fun s =>
        decide (s.caller = .send) && c.entry.toNat + s.offset == c.edge.site.toNat &&
          s.setup == c.edge.setup && s.call == c.edge.call && s.continuation == c.edge.resume
  | .remove =>
    let s := RangesRemove.Registered.site p .send
    c.entry == RangesRemove.Registered.linkedEntry p &&
      c.entry - BitVec.ofInt 64 s.displacement == c.edge.site &&
      s.call == c.edge.call && s.continuation == c.edge.resume
  | .frame =>
    let m := StreamFrame.Registered.linkMap p
    c.entry == m.entry && m.incoming.any fun e =>
      e.site == c.edge.site && e.setup == c.edge.setup && e.call == c.edge.call &&
        e.resume == c.edge.resume
  | .mark =>
    (Elicit.Registered.incoming p).any fun s =>
      c.entry.toNat + s.1 == c.edge.site.toNat && c.edge.resume.length == s.2
  | .record => true

def roster : List Callee :=
  [.index,.admission,.varint,.varint,.varint,.record,.mark,
    .admission,.varint,.varint,.record,.mark,
    .admission,.varint,.varint,.record,.mark,.remove,.frame]

theorem counts (p : Profile) :
    (linkMap p).incoming.length = 1 ∧ (linkMap p).nested.map Child.kind = roster ∧
    ((linkMap p).incoming.map (·.site)).Nodup ∧
    ((linkMap p).nested.map (·.edge.site)).Nodup := by
  cases p <;> decide +kernel

theorem callers (p : Profile) :
    ∀ e ∈ (linkMap p).incoming, edgeOK p (linkMap p).entry e = true := by
  rw [← List.all_eq_true]
  cases p <;> decide +kernel

theorem children (p : Profile) :
    ∀ c ∈ (linkMap p).nested, edgeOK p c.entry c.edge = true ∧
      window p c.edge = true ∧ matchesChild p c = true := by
  have h : ((linkMap p).nested.all fun c =>
      edgeOK p c.entry c.edge && window p c.edge && matchesChild p c) = true := by
    cases p <;> decide +kernel
  intro c hc
  have fact := List.all_eq_true.mp h c hc
  simpa only [Bool.and_eq_true,and_assoc] using fact

end Quic.StreamOut.Registered
