import Expected.QuicTPIntARM64Baseline
import Expected.QuicTPWriteData
import Expected.QuicTPWriteARM64Platform
import Expected.QuicTPWriteGrants

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def profile : OS → TPInt.ARM64.Profile
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def resident {os : OS} (a : Invocation os) (m : Memory) :=
  ∀ v, ¬ Writable os.profile a.b v → m.read8 v = a.initial.mem.read8 v

def exec {os : OS} (a : Invocation os) : Address → Prop := (fun v => a.initial.mem.canExec v 1 = true)

structure Environment {os : OS} (a : Invocation os) : Prop where
  slide : Relocation a.caller
  mapped : ∀ l : TPInt.Registered.Load (target os.profile), l.slide = a.caller.slide →
    ∀ pair ∈ TPInt.Registered.ranges l TPInt.ARM64.RegisteredTarget.body Vlen.ARM64.imageBytes Vput.ARM64.imageBytes,
      let r : Region := ⟨pair.1,pair.2.length⟩
      r.Disjoint (a.b.scratch os.profile) ∧
      TPInt.Registered.Loaded a.initial.mem.read8 (exec a) pair.1 pair.2 ∧
      ∀ v, r.Contains v → ¬ Writable os.profile a.b v
  bodyValid : (Region.mk (a.b.child .integer) 400).Valid
  bodyApart : (Region.mk (a.b.child .integer) 400).Disjoint (a.b.scratch os.profile)
  widthValid : (Region.mk (TPInt.ARM64.widthBase (a.b.child .integer)) 76).Valid
  widthApart : (Region.mk (TPInt.ARM64.widthBase (a.b.child .integer)) 76).Disjoint (a.b.scratch os.profile)
  writerValid : (Region.mk (TPInt.ARM64.writerBase (a.b.child .integer)) 128).Valid
  writerApart : (Region.mk (TPInt.ARM64.writerBase (a.b.child .integer)) 128).Disjoint (a.b.scratch os.profile)
  aligned : a.b.entry.toNat % 4 = 0
  text : ∀ m, resident a m → (∀ v, m.perm v = a.initial.mem.perm v) →
    TPInt.ARM64.HasImage (a.b.child .integer) m ∧ Vlen.ARM64.HasImage (TPInt.ARM64.widthBase (a.b.child .integer)) m ∧ Vput.ARM64.HasImage (TPInt.ARM64.writerBase (a.b.child .integer)) m

structure Guest (os : OS) where
  call : Invocation os
  env : Environment call
  job : Input

def Admitted {os : OS} (l : Load os.profile) (g : Guest os) :=
  Loaded l g.call ∧ Inputs g.call.b (bytes g.call.initial.mem) g.job

abbrev CallLog := (TPInt.ARM64.RegisteredTarget.model .linux).Trace

def charge (log : CallLog) : Nat := (TPInt.ARM64.RegisteredTarget.model .linux).count log

def children {os : OS} (a : Invocation os) : Children State where
  Log := CallLog
  run _ s t := TPInt.ARM64.Returned s t
  witness _ s t es := ∃ (k : Fin 6) (c : TPInt.ARM64.RegisteredTarget.Call (profile os)),
    c.s = s ∧ c.load.base = a.b.child .integer ∧ c.load.slide = a.caller.slide ∧
    c.load.edge.site = (a.calls k).linkedCall ∧ c.load.ret = continuation (a.calls k) ∧
    c.lease = loan os.profile a.b (exec a) ∧
    TPInt.Registered.Witness (TPInt.ARM64.RegisteredTarget.model (profile os)) c t es

end Quic.TPWrite.ARM64
