import Expected.QuicFramesOutLength
import Expected.QuicFramesOutARM64Platform
import Expected.QuicVput2ARM64Baseline

namespace Quic.FramesOut.ARM64

open Arm64 Quic.Baseline
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile Public)

structure LengthImage {os : OS} (a : Invocation os) : Prop where
  valid : (lengthCode os.profile a.b).Valid
  protectedData : ∀ v, (lengthCode os.profile a.b).Contains v → untouched os.profile a.b v
  stack : (a.b.stack os.profile).Disjoint (lengthCode os.profile a.b)
  aligned : a.b.entry.toNat % 4 = 0
  image : ∀ m : Memory,
    (∀ v, (lengthCode os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Vput2.ARM64.HasImage (a.b.child .length) m

def LengthLoaded : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Vput2.ARM64.LoadedEntry .linux
  | .macos => Vput2.ARM64.LoadedEntry .macos
  | .windows => Vput2.ARM64.LoadedEntry .windows

def LengthObserved : (os : OS) → Load os.profile → Arm64.State → Public → Prop
  | .linux,d,s,key => Vput2.ARM64.publicKey .linux d s = key ∧ Vput2.ARM64.Projected (os := .linux) d s
  | .macos,d,s,key => Vput2.ARM64.publicKey .macos d s = key ∧ Vput2.ARM64.Projected (os := .macos) d s
  | .windows,d,s,key => Vput2.ARM64.publicKey .windows d s = key ∧ Vput2.ARM64.Projected (os := .windows) d s

def lengthRun (b : Buffers) (s t : Arm64.State) := Vput2.ARM64.execute (b.child .length) s = t

def lengthChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withLength rest (lengthRun a.b) fun s t key =>
    let d := a.calls (lengthSite os.profile)
    LengthLoaded os d s ∧ LengthObserved os d s key ∧
      Vput2.Contract.Footprint os.profile key ∧ lengthRun a.b s t

end Quic.FramesOut.ARM64
