import Expected.QuicFrameAckLinked
import Expected.QuicOnAckLinked
import Expected.QuicV2Linked
import Expected.QuicV3Images
import Expected.QuicSpaceImages
import Proofs.QuicTPReadLinked

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

open TPRead.Registered (edgeOK relocated)

def edgeWindow (p : Profile) (e : Edge) : Bool :=
  let off := e.site.toNat - (linkMap p).entry.toNat
  let start := off - e.setup.length
  let finish := off + e.call.length
  let span := e.setup ++ e.call ++ e.resume
  decide ((linkMap p).entry.toNat + e.setup.length ≤ e.site.toNat) &&
    (sites p).contains start && (sites p).contains off && (sites p).contains finish &&
    (sites p).contains (finish + e.resume.length) &&
    ((image p).drop start).take span.length == span

def matchesChild (p : Profile) (c : Child) : Bool :=
  let e := c.edge
  match c.kind with
  | .space =>
    c.entry == Space.Registered.linkedEntry p &&
      (Space.Registered.incoming p).any fun s =>
        c.entry.toNat + s.offset == e.site.toNat && s.call == e.call && s.continuation == e.resume
  | .triple =>
    c.entry == V3.Linked.entry p && (V3.Linked.sites p).any fun s =>
      s.pc == e.site.toNat && s.prefixBytes == e.setup && s.op == e.call && s.next == e.resume
  | .single =>
    (Vget.Registered.incoming p).any fun s =>
      c.entry.toNat + s.offset == e.site.toNat && s.call == e.call && s.continuation == e.resume
  | .pair =>
    let m := V2.Linked.sites p
    m.entry == c.entry && m.incoming.any fun s =>
      s.site == e.site && s.dest == c.entry && s.setup == e.setup &&
      s.bytes == e.call && s.resumeBytes == e.resume
  | .recovery =>
    let m := OnAck.Registered.linkMap p
    m.entry == c.entry && m.incoming.any fun s =>
      s.site == e.site && s.setup == e.setup && s.call == e.call && s.resume == e.resume

def roster : List Callee :=
  [.triple,.space,.single,.pair,.triple,.recovery]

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
      edgeWindow p c.edge = true ∧ matchesChild p c = true := by
  have h : ((linkMap p).nested.all fun c =>
      edgeOK p c.entry c.edge && edgeWindow p c.edge && matchesChild p c) = true := by
    cases p <;> decide +kernel
  intro c hc
  have fact := List.all_eq_true.mp h c hc
  simpa only [Bool.and_eq_true,and_assoc] using fact

end Quic.FrameAck.Registered
