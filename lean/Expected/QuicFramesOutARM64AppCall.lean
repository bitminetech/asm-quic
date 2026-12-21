import Expected.QuicFramesOutARM64Platform
import Expected.QuicFramesOutAppLayout
import Expected.QuicAppFramesARM64Machine

noncomputable section
namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)


def appGuest {os : OS} (a : Invocation os) (d : AppMap os.profile)
    (q : Quic.FramesOut.State) (s : Arm64.State) : AppFrames.ARM64.Invocation os :=
  ⟨s,a.calls (appSite os.profile),d.calls,appBuf os.profile a.b q (a.b.entry+1020) d.targets,
    a.publicHeader,a.payloadLoan⟩

structure AppImage {os : OS} (a : Invocation os) (d : AppMap os.profile) where
  text : AppText os.profile a.b d.targets
  link : AppFrames.Registered.Resolved (a.calls (appSite os.profile)) d.calls
  target : ∀ i, d.targets (AppFrames.Registered.callSite i).kind = (d.calls i).actualEntry
  executable : ∀ v n, inside (appText os.profile a.b) v n → a.initial.mem.canExec v n = true
  image : ∀ m : Memory, (∀ v, (appText os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    AppFrames.ARM64.HasImage (a.b.child .application) m ∧
      readsImage m.read8 (a.b.child .application) (AppFrames.Registered.fetchImage os.profile)
  nested : ∀ q s, (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
      (bytes s.mem) v.toNat = (bytes a.initial.mem) v.toNat) →
    AppFrames.ARM64.Loaded (a.calls (appSite os.profile)) (appGuest a d q s) →
    AppFrames.ARM64.Images (appGuest a d q s) d.writer d.ring

abbrev AppLog := List (AppFrames.Registered.Observation
  (AppFrames.Registered.NestedLog AppFrames.ARM64.PutLog AddRef.ARM64.Event StreamRef.ARM64.Event
    RangesRemove.ARM64.Event))

def appSteps {os : OS} (u : AppFrames.ARM64.Invocation os) (d : AppMap os.profile) :=
  let indexed := AppFrames.ARM64.indexChildren u (AppFrames.ARM64.writerChild u d.writer d.ring)
  let rest := AppFrames.ARM64.recordChildren u (AppFrames.ARM64.markChildren u indexed)
  AppFrames.ARM64.gateChildren u d.ring
    (AppFrames.ARM64.varintChildren u rest)

def appRun {os : OS} (a : Invocation os) (d : AppMap os.profile) (s t : Arm64.State) :=
  ∃ q, let u := appGuest a d q s
       AppFrames.Registered.First AppFrames.ARM64.engine os.profile u.b (appSteps u d) s t

def appChecked {os : OS} (a : Invocation os) (d : AppMap os.profile) (s t : Arm64.State) (es : AppLog) :=
  ∃ q, let u := appGuest a d q s
       AppFrames.ARM64.Loaded (a.calls (appSite os.profile)) u ∧
       ∃ img : AppFrames.ARM64.Images u d.writer d.ring,
         AppFrames.Registered.Route AppFrames.ARM64.engine os.profile u.b (AppFrames.ARM64.children img) es s t ∧
         AppFrames.Registered.cost (AppFrames.Registered.charge os.profile) es ≤ AppFrames.Registered.budget u.b

def appChildren {os : OS} (a : Invocation os) (d : AppMap os.profile) (rest : Children Arm64.State) :=
  withApplication rest (appRun a d) (appChecked a d)

end Quic.FramesOut.ARM64
