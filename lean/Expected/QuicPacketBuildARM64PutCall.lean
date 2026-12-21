import Expected.QuicVputARM64Baseline
import Expected.QuicPacketBuildVarint
import Expected.QuicPacketBuildARM64Platform

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def putCode (b : Buffers) : Region := ⟨b.child .varint,128⟩

structure PutImage {os : OS} (a : Invocation os) : Prop where
  valid : (putCode a.b).Valid
  stack : (a.b.stack os.profile).Disjoint (putCode a.b)
  protectedData : ∀ v, (putCode a.b).Contains v → untouched os.profile a.b v
  separate : (a.b.code os.profile).Disjoint (putCode a.b)

  aligned : a.b.entry.toNat % 4 = 0
  image : ∀ m : Memory,
    (∀ v, (putCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Vput.ARM64.HasImage (a.b.child .varint) m

def PutLoaded : (os : OS) → Load os.profile → Arm64.State → Prop
  | .linux => Vput.ARM64.LoadedEntry .linux
  | .windows => Vput.ARM64.LoadedEntry .windows
  | .macos => Vput.ARM64.LoadedEntry .macos

abbrev PutLog := List Vput.ARM64.Observation

def varintChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withVarint (α := PutLog) rest
    (fun s t => ∃ es, Vput.ARM64.final (a.b.child .varint) s = some (t,es))
    (fun s t es => ∃ k : VarField, PutLoaded os (a.calls (k.site os.profile)) s ∧
      Vput.ARM64.final (a.b.child .varint) s = some (t,es) ∧
      Vput.ARM64.ObservationsAllowed (a.b.child .varint) s es ∧ Vput.ARM64.fuel s ≤ 62)

end Quic.PacketBuild.ARM64
