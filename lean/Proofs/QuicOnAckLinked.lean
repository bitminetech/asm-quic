import Expected.QuicOnAckLinked
import Expected.QuicSpaceImages
import Expected.QuicRecordAtContract
import Expected.QuicRecordGoneArtifact
import Expected.QuicRTTSampleContract
import Expected.QuicDetectLossImages
import Expected.QuicCCAckedRFCContract
import Expected.QuicRingTidyLinked
import Expected.QuicSetLossTimerRFCArtifact
import Proofs.QuicTPReadLinked

namespace Quic.OnAck.Registered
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

def timerProfile : Profile → PTOPeriod.Linked.Profile
  | .linuxArm => .linuxArm
  | .windowsArm => .windowsArm
  | .macosArm => .macosArm
  | .linuxX86 => .linuxX86
  | .windowsX86 => .windowsX86
  | .macosX86 => .macosX86
  | .linuxRV => .linuxRV

def matchesChild (p : Profile) (c : Child) : Bool :=
  let e := c.edge
  match c.kind with
  | .space =>
    c.entry == Space.Registered.linkedEntry p &&
      (Space.Registered.incoming p).any fun s =>
        c.entry.toNat + s.offset == e.site.toNat && s.call == e.call && s.continuation == e.resume
  | .recordAt =>
    (RecordAt.Registered.incoming p).any fun s =>
      c.entry.toNat + s.offset == e.site.toNat && s.call == e.call && s.continuation == e.resume
  | .gone =>
    let m := RecordGone.Registered.linkMap p
    c.entry == m.entry && m.incoming.any fun (head, s) =>
      s.site == e.site && s.call == e.call && s.next == e.resume &&
        head.flatMap Prod.snd == e.setup
  | .detect =>
    let m := DetectLoss.Registered.linkMap p
    c.entry == m.entry && m.incoming.any fun (head, s) =>
      s.site == e.site && s.call == e.call && s.next == e.resume &&
        head.flatMap Prod.snd == e.setup
  | .rtt =>
    let s := RTTSample.Registered.incoming p
    e.site.toNat + s.distance == c.entry.toNat && s.call == e.call && s.continuation == e.resume
  | .growth =>
    let s := CCAckedRFC.Registered.incoming p
    e.site.toNat + s.distance == c.entry.toNat && s.call == e.call && s.continuation == e.resume
  | .tidy =>
    c.entry == RingTidy.Linked.entry p && (RingTidy.Linked.incoming p).any fun s =>
      c.entry.toNat + s.offset == e.site.toNat && RingTidy.Linked.callBytes p s == e.call &&
        s.continuation == e.resume
  | .timer =>
    let q := timerProfile p
    c.entry == SetLossTimer.RFC9002.Artifact.entry q &&
      (SetLossTimer.RFC9002.Artifact.incoming q).any fun s =>
        s.symbol == "quic_on_ack" && (c.entry.toNat : Int) + s.offset == (e.site.toNat : Int) &&
          s.call == e.call && s.continuation == e.resume

def roster : List Callee :=
  [.space,.recordAt,.gone,.rtt,.detect,.recordAt,.growth,.tidy,.space,.timer]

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

end Quic.OnAck.Registered
