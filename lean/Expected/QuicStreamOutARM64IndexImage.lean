import Expected.QuicStreamOutIndexCall
import Expected.QuicStreamOutARM64Platform
import Expected.QuicStreamIndexARM64

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered

structure IndexImage {os : OS} (a : Invocation os) : Prop where
  region : IndexRegion os.profile a.b
  code : ∀ m : Memory, (∀ v, (indexText os.profile a.b).Contains v →
      m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → StreamIndex.ARM64.HasImage (a.b.child .index) m

def indexGrant (os : OS) (a : Invocation os) (s : Arm64.State) : Prop :=
  match os, a with
  | .linux, a => StreamIndex.ARM64.Entry .linux (a.calls (indexSite .linuxArm)) s
  | .windows, a => StreamIndex.ARM64.Entry .windows (a.calls (indexSite .windowsArm)) s
  | .macos, a => StreamIndex.ARM64.Entry .macos (a.calls (indexSite .macosArm)) s

def indexRun {os : OS} (a : Invocation os) (s : Arm64.State) (log : List StreamIndex.Registered.TraceEvent)
    (t : Arm64.State) : Prop :=
  log.length = 10 ∧ Quic.Rd8.ARM64.Fetched (StreamIndex.ARM64.program (a.calls (indexSite os.profile)).actualEntry) s log t

def indexChild {os : OS} (a : Invocation os) (rest : Children Arm64.State) : Children Arm64.State :=
  withIndex rest (indexRun a) (indexGrant os a)

end Quic.StreamOut.ARM64
