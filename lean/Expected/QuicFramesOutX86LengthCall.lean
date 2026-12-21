import Expected.QuicFramesOutLength
import Expected.QuicFramesOutX86Platform
import Expected.QuicVput2X86Baseline

namespace Quic.FramesOut.X86_64

open X86 Quic.Baseline
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile Public)

structure LengthImage {os : OS} (a : Invocation os) : Prop where
  valid : (lengthCode os.profile a.b).Valid
  protectedData : ∀ v, (lengthCode os.profile a.b).Contains v → untouched os.profile a.b v
  stack : (a.b.stack os.profile).Disjoint (lengthCode os.profile a.b)
  executable : ∀ v, (lengthCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ i, i < Vput2.X86_64.bytes.length →
    a.initial.mem.read (a.b.child .length + BitVec.ofNat 64 i) = Vput2.X86_64.bytes[i]!.toBitVec

def lengthState {os : OS} (a : Invocation os) (s : Cpu) : Vput2.X86_64.State :=
  ⟨s,a.readable,a.writable,a.executable⟩

def LengthLoaded : (os : OS) → Load os.profile → Vput2.X86_64.State → Prop
  | .linux => Vput2.X86_64.LoadedEntry .linux
  | .macos => Vput2.X86_64.LoadedEntry .macos
  | .windows => Vput2.X86_64.LoadedEntry .windows

def LengthObserved : (os : OS) → Load os.profile → Vput2.X86_64.State → Public → Prop
  | .linux,d,s,key => Vput2.X86_64.publicKey .linux d s = key ∧ Vput2.X86_64.Projected (os := .linux) d s
  | .macos,d,s,key => Vput2.X86_64.publicKey .macos d s = key ∧ Vput2.X86_64.Projected (os := .macos) d s
  | .windows,d,s,key => Vput2.X86_64.publicKey .windows d s = key ∧ Vput2.X86_64.Projected (os := .windows) d s

def lengthRun (b : Buffers) (s t : Cpu) := Vput2.X86_64.final (b.child .length) s = t

def lengthChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withLength rest (lengthRun a.b) fun s t key =>
    let d := a.calls (lengthSite os.profile)
    LengthLoaded os d (lengthState a s) ∧ LengthObserved os d (lengthState a s) key ∧
      Vput2.Contract.Footprint os.profile key ∧ lengthRun a.b s t

end Quic.FramesOut.X86_64
