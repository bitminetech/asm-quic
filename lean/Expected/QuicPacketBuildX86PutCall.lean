import Expected.QuicVputX86_64Baseline
import Expected.QuicPacketBuildVarint
import Expected.QuicPacketBuildX86Platform

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def putCode (b : Buffers) : Region := ⟨b.child .varint,Vput.X86_64.bytes.length⟩

structure PutImage {os : OS} (a : Invocation os) : Prop where
  valid : (putCode a.b).Valid
  stack : (a.b.stack os.profile).Disjoint (putCode a.b)
  protectedData : ∀ v, (putCode a.b).Contains v → untouched os.profile a.b v
  separate : (a.b.code os.profile).Disjoint (putCode a.b)

  executable : ∀ v, (putCode a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (putCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    Vput.X86_64.memoryImage (a.b.child .varint) m = Vput.X86_64.bytes

def PutLoaded : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Vput.X86_64.LoadedEntry .linux
  | .windows => Vput.X86_64.LoadedEntry .windows
  | .macos => Vput.X86_64.LoadedEntry .macos

abbrev PutLog := List Vput.X86_64.Observation

def varintChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withVarint (α := PutLog) rest
    (fun s t => ∃ es, Vput.X86_64.final (a.b.child .varint) s = some (t,es))
    (fun s t es => ∃ k : VarField, PutLoaded os (a.calls (k.site os.profile)) s ∧
      Vput.X86_64.final (a.b.child .varint) s = some (t,es) ∧
      Vput.X86_64.ObservationsAllowed (a.b.child .varint) s es ∧ Vput.X86_64.fuel s ≤ 62)

end Quic.PacketBuild.X86_64
