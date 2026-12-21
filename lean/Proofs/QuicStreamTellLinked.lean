import Expected.QuicStreamTellLinked
import Expected.QuicActionImages
import Expected.QuicStreamCreditBaseline
import Expected.QuicStreamHandleImages
import Expected.QuicConnHandleImages
import Proofs.QuicTPReadLinked

namespace Quic.StreamTell.Registered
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

/-- Room and Copy use load-relative specifications. These are the
concrete placements at which the caller instantiates those specifications. -/
def relativeEntries : Profile → Address × Address
  | .linuxX86 => (0x239c30,0x2397c0)
  | .windowsX86 => (0x140014300,0x140013e90)
  | .macosX86 => (0x100009ab0,0x100009640)
  | .linuxArm => (0x248300,0x247e30)
  | .windowsArm => (0x140012800,0x140012330)
  | .macosArm => (0x100009220,0x100008d50)
  | .linuxRV => (0x4c260,0x4be40)

def matchesChild (p : Profile) (c : Child) : Bool :=
  match c.kind with
  | .room => c.entry == (relativeEntries p).1
  | .copy => c.entry == (relativeEntries p).2
  | .action =>
    c.entry == Action.Registered.linkedEntry p &&
      (Action.Registered.linkedCalls p).contains c.edge.site
  | .credit =>
    c.entry == StreamCredit.linkedEntry p &&
      (StreamCredit.linkedCalls p).contains c.edge.site
  | .streamHandle =>
    c.entry == StreamHandle.Linked.entry p &&
      (StreamHandle.Linked.incoming p).any fun s =>
        c.entry.toNat + s.offset == c.edge.site.toNat &&
          s.setup == c.edge.setup && s.call == c.edge.call && s.continuation == c.edge.resume
  | .connHandle =>
    c.entry == ConnHandle.Registered.linkedEntry p &&
      (ConnHandle.Registered.incoming p).any fun s =>
        (c.entry.toNat : Int) + s.offset == (c.edge.site.toNat : Int) &&
          s.setup == c.edge.setup && s.call == c.edge.call && s.continuation == c.edge.resume
  | .heapFree =>
    (HeapFree.Registered.edges p).any fun s =>
      s.linkedEntry == c.entry && s.linkedCall == c.edge.site &&
        s.bytes == c.edge.call && s.continuation == c.edge.resume
  | .release =>
    let m := StreamFree.Registered.linkMap p
    c.entry == m.entry && m.incoming.any fun e =>
      e.site == c.edge.site && e.setup == c.edge.setup && e.call == c.edge.call &&
        e.resume == c.edge.resume

def roster : List Callee :=
  [.room,.action,.streamHandle,.connHandle,
   .room,.action,.streamHandle,.copy,.heapFree,
   .room,.action,.streamHandle,.room,.action,.streamHandle,
   .room,.action,.streamHandle,.credit,.release]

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

end Quic.StreamTell.Registered
