import Expected.QuicFramesOutX86Platform
import Expected.QuicFramesOutAppLayout
import Expected.QuicAppFramesX86Machine

noncomputable section
namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)


def appGuest {os : OS} (a : Invocation os) (d : AppMap os.profile)
    (q : Quic.FramesOut.State) (s : Cpu) : AppFrames.X86_64.Invocation os :=
  ⟨s,a.calls (appSite os.profile),d.calls,appBuf os.profile a.b q (a.b.entry+1112) d.targets,
    a.publicHeader,a.payloadLoan,a.readable,a.writable,a.executable⟩

structure AppImage {os : OS} (a : Invocation os) (d : AppMap os.profile) where
  text : AppText os.profile a.b d.targets
  link : AppFrames.Registered.Resolved (a.calls (appSite os.profile)) d.calls
  target : ∀ i, d.targets (AppFrames.Registered.callSite i).kind = (d.calls i).actualEntry
  executable : ∀ v, (appText os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : readsImage a.initial.mem.read (a.b.child .application) AppFrames.Registered.x86Image
  nested : ∀ q s, (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
      (bytes s.mem) v.toNat = (bytes a.initial.mem) v.toNat) →
    AppFrames.X86_64.Loaded (a.calls (appSite os.profile)) (appGuest a d q s) →
    AppFrames.X86_64.Images (appGuest a d q s) d.writer d.ring

abbrev AppLog := List (AppFrames.Registered.Observation
  (AppFrames.Registered.NestedLog AppFrames.X86_64.PutLog AddRef.X86_64.Event StreamRef.X86_64.Event
    RangesRemove.X86_64.Event))

def appSteps {os : OS} (u : AppFrames.X86_64.Invocation os) (d : AppMap os.profile) :=
  let indexed := AppFrames.X86_64.indexChildren u (AppFrames.X86_64.writerChild u d.writer d.ring)
  let rest := AppFrames.X86_64.recordChildren u (AppFrames.X86_64.markChildren u indexed)
  AppFrames.X86_64.gateChildren u d.ring
    (AppFrames.X86_64.varintChildren u rest)

def appRun {os : OS} (a : Invocation os) (d : AppMap os.profile) (s t : Cpu) :=
  ∃ q, let u := appGuest a d q s
       AppFrames.Registered.First AppFrames.X86_64.engine os.profile u.b (appSteps u d) s t

def appChecked {os : OS} (a : Invocation os) (d : AppMap os.profile) (s t : Cpu) (es : AppLog) :=
  ∃ q, let u := appGuest a d q s
       AppFrames.X86_64.Loaded (a.calls (appSite os.profile)) u ∧
       ∃ img : AppFrames.X86_64.Images u d.writer d.ring,
         AppFrames.Registered.Route AppFrames.X86_64.engine os.profile u.b (AppFrames.X86_64.children img) es s t ∧
         AppFrames.Registered.cost (AppFrames.Registered.charge os.profile) es ≤ AppFrames.Registered.budget u.b

def appChildren {os : OS} (a : Invocation os) (d : AppMap os.profile) (rest : Children Cpu) :=
  withApplication rest (appRun a d) (appChecked a d)

end Quic.FramesOut.X86_64
