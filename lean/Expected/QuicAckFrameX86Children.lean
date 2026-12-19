import Expected.QuicVputX86_64Baseline
import Expected.QuicAckFrameData
import Expected.QuicAckFrameX86Platform

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def putCode (b : Buffers) : Region := ⟨b.child .put,Vput.X86_64.bytes.length⟩

structure Environment {os : OS} (a : Invocation os) : Prop where
  valid : (putCode a.b).Valid
  answer : a.b.output.Disjoint (putCode a.b)
  state : a.b.arena.Disjoint (putCode a.b)
  stack : (a.b.stack os.profile).Disjoint (putCode a.b)
  separate : (a.b.code os.profile).Disjoint (putCode a.b)

  executable : ∀ v, (putCode a.b).Contains v → a.executable v ∧ canonical v = true
  image : ∀ m : Mem,
    (∀ v, (putCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    Vput.X86_64.memoryImage (a.b.child .put) m = Vput.X86_64.bytes

def PutLoaded : (os : OS) → Load os.profile → Cpu → Prop
  | .linux => Vput.X86_64.LoadedEntry .linux
  | .windows => Vput.X86_64.LoadedEntry .windows
  | .macos => Vput.X86_64.LoadedEntry .macos

structure Guest (os : OS) where
  call : Invocation os
  env : Environment call
  job : Input

def Admitted {os : OS} (l : Load os.profile) (g : Guest os) :=
  Loaded l g.call ∧ Inputs g.call.b (bytes g.call.initial.mem) g.job

abbrev CallLog := List Vput.X86_64.Observation

def charge (_ : CallLog) : Nat := 62

def children {os : OS} (a : Invocation os) : Children Cpu where
  Log := CallLog
  run _ s t := ∃ es, Vput.X86_64.final (a.b.child .put) s = some (t, es)
  witness _ s t es := ∃ k, PutLoaded os (a.calls k) s ∧
    Vput.X86_64.final (a.b.child .put) s = some (t, es) ∧
    Vput.X86_64.ObservationsAllowed (a.b.child .put) s es ∧ Vput.X86_64.fuel s ≤ charge es

end Quic.AckFrame.X86_64
