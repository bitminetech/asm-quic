import Expected.QuicFramesOutX86Platform
import Expected.QuicFramesOutPendingCall
import Models.QuicAppPendingX86_64Baseline

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)

structure PendingImage {os : OS} (a : Invocation os) : Prop where
  text : PendingText os.profile a.b
  owner : ListOwner a.b (a.initial.mem.readSize .q)
  child : Quic.AppPending.X86_64.Loaded (a.b.child .pending) a.initial.mem
  executable : ∀ v, (pendingText os.profile a.b).Contains v → a.executable v ∧ canonical v = true

def pendingOS : OS → Quic.Expected.AppPending.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def pendingLoad {os : OS} (l : Load os.profile) : Load (pendingOS os).profile := by
  cases os <;> exact l

def queryLoad {os : OS} (a : Invocation os) := pendingLoad (a.calls (pendingSite os.profile))

def pendingExec {os : OS} (a : Invocation os) (s : Cpu) (es : PendingLog) (t : Cpu) :=
  Quic.Expected.AppPending.X86_64.Executes (queryLoad a).actualEntry
    (Quic.Expected.AppPending.Baseline.returnPC (queryLoad a)) es s t

def pendingRaw {os : OS} (a : Invocation os) (s t : Cpu) := ∃ es, pendingExec a s es t

def pendingChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withPending rest (pendingRaw a) fun s t es =>
    ∃ args indices,
      let m := Quic.Expected.AppPending.X86_64.registered (pendingOS os)
      let u := s
      m.entry (queryLoad a) args indices u ∧ m.run (queryLoad a) u es t ∧
        ∀ e ∈ es, Quic.Expected.AppPending.Baseline.Allowed os.profile (m.key (queryLoad a) args indices u) e

end Quic.FramesOut.X86_64
