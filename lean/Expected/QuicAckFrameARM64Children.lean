import Expected.QuicVputARM64Baseline
import Expected.QuicAckFrameData
import Expected.QuicAckFrameARM64Platform

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def putCode (b : Buffers) : Region := ⟨b.child .put,128⟩

structure Environment {os : OS} (a : Invocation os) : Prop where
  valid : (putCode a.b).Valid
  answer : a.b.output.Disjoint (putCode a.b)
  state : a.b.arena.Disjoint (putCode a.b)
  stack : (a.b.stack os.profile).Disjoint (putCode a.b)
  separate : (a.b.code os.profile).Disjoint (putCode a.b)

  aligned : a.b.entry.toNat % 4 = 0
  image : ∀ m : Memory,
    (∀ v, (putCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Vput.ARM64.HasImage (a.b.child .put) m

def PutLoaded : (os : OS) → Load os.profile → State → Prop
  | .linux => Vput.ARM64.LoadedEntry .linux
  | .windows => Vput.ARM64.LoadedEntry .windows
  | .macos => Vput.ARM64.LoadedEntry .macos

structure Guest (os : OS) where
  call : Invocation os
  env : Environment call
  job : Input

def Admitted {os : OS} (l : Load os.profile) (g : Guest os) :=
  Loaded l g.call ∧ Inputs g.call.b (bytes g.call.initial.mem) g.job

abbrev CallLog := List Vput.ARM64.Observation

def charge (_ : CallLog) : Nat := 62

def children {os : OS} (a : Invocation os) : Children State where
  Log := CallLog
  run _ s t := ∃ es, Vput.ARM64.final (a.b.child .put) s = some (t, es)
  witness _ s t es := ∃ k, PutLoaded os (a.calls k) s ∧
    Vput.ARM64.final (a.b.child .put) s = some (t, es) ∧
    Vput.ARM64.ObservationsAllowed (a.b.child .put) s es ∧ Vput.ARM64.fuel s ≤ charge es

end Quic.AckFrame.ARM64
