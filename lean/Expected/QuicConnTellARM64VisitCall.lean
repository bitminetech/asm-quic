import Expected.QuicConnTellVisitCall
import Expected.QuicConnTellARM64Platform
import Expected.QuicStreamTellARM64Machine

noncomputable section
namespace Quic.ConnTell.ARM64
open Quic.ConnTell.Registered
open Quic.Baseline 
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Arm64

variable {os : OS}

def visitInput (a : Invocation os) (z : VisitLinks os.profile) (s : Arm64.State)
    (prior : List Nat) (x : Stream) (xs : List Stream) (tx : List Nat) : StreamTell.ARM64.Invocation os :=
  ⟨s,a.calls (visitSite os.profile),z.calls,z.args a.b a.calls prior x xs,x.queue,tx⟩

def visitRun (a : Invocation os) (z : VisitLinks os.profile) (s t : Arm64.State) : Prop :=
  ∃ prior x xs tx,
    let d := visitInput a z s prior x xs tx
    StreamTell.Registered.First StreamTell.ARM64.engine os.profile d.b (StreamTell.ARM64.allCalls d z.inner z.deps) s t

def visitWitness (a : Invocation os) (z : VisitLinks os.profile) (s t : Arm64.State) (es : VisitLog) : Prop :=
  ∃ prior x xs tx,
    let d := visitInput a z s prior x xs tx
    StreamTell.ARM64.Loaded (a.calls (visitSite os.profile)) d ∧
    StreamTell.ARM64.Images d z.inner z.deps ∧
    StreamTell.Registered.Route StreamTell.ARM64.engine os.profile d.b (StreamTell.ARM64.allCalls d z.inner z.deps) es s t

def visitChildren (a : Invocation os) (z : VisitLinks os.profile) (rest : Children Arm64.State) :=
  withVisit rest (visitRun a z) (visitWitness a z)

def visitFixed (a : Invocation os) (s : Arm64.State) : Prop :=
  (∀ v, untouched os.profile a.b v → s.mem.read8 v = a.initial.mem.read8 v) ∧
    ∀ v, s.mem.perm v = a.initial.mem.perm v

structure VisitImage (a : Invocation os) (z : VisitLinks os.profile) : Prop where
  span : VisitSpan os.profile a.b a.calls z
  executable : ∀ v n, inside (visitCode os.profile a.b) v n → a.initial.mem.canExec v n = true
  text : ∀ prior x xs tx s, visitFixed a s → ∀ m : Memory,
    StreamTell.Registered.Immutable os.profile (z.args a.b a.calls prior x xs) m.read8 s.mem.read8 →
    (∀ v, m.perm v = s.mem.perm v) → StreamTell.ARM64.Text (visitInput a z s prior x xs tx) m
  images : ∀ prior x xs tx s, visitFixed a s →
    StreamTell.ARM64.Images (visitInput a z s prior x xs tx) z.inner z.deps

end Quic.ConnTell.ARM64
