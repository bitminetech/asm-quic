import Expected.QuicFramesOutARM64Platform
import Expected.QuicFramesOutPendingCall
import Models.QuicAppPendingARM64Baseline

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)

structure PendingImage {os : OS} (a : Invocation os) : Prop where
  text : PendingText os.profile a.b
  owner : ListOwner a.b (a.initial.mem.read64)
  child : Quic.Expected.AppPending.ARM64.HasImage (a.b.child .pending) a.initial.mem

def pendingOS : OS → Quic.Expected.AppPending.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def pendingLoad {os : OS} (l : Load os.profile) : Load (pendingOS os).profile := by
  cases os <;> exact l

def queryLoad {os : OS} (a : Invocation os) := pendingLoad (a.calls (pendingSite os.profile))

def pendingExec {os : OS} (a : Invocation os) (s : Arm64.State) (es : PendingLog) (t : Arm64.State) :=
  Quic.Expected.AppPending.ARM64.Executes (queryLoad a).actualEntry
    (Quic.Expected.AppPending.Baseline.returnPC (queryLoad a)) es s t

def pendingRaw {os : OS} (a : Invocation os) (s t : Arm64.State) := ∃ es, pendingExec a s es t

def pendingChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withPending rest (pendingRaw a) fun s t es =>
    ∃ args indices,
      let m := Quic.Expected.AppPending.ARM64.registered (pendingOS os)
      let u := s
      m.entry (queryLoad a) args indices u ∧ m.run (queryLoad a) u es t ∧
        ∀ e ∈ es, Quic.Expected.AppPending.Baseline.Allowed os.profile (m.key (queryLoad a) args indices u) e

end Quic.FramesOut.ARM64
