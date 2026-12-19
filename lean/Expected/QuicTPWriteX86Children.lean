import Expected.QuicTPIntX86_64Baseline
import Expected.QuicTPWriteData
import Expected.QuicTPWriteX86Platform
import Expected.QuicTPWriteGrants

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def profile : OS → TPInt.X86_64.Profile
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def resident {os : OS} (a : Invocation os) (m : Mem) :=
  ∀ v, ¬ Writable os.profile a.b v → m.read v = a.initial.mem.read v

def exec {os : OS} (a : Invocation os) : Address → Prop := a.executable

structure Environment {os : OS} (a : Invocation os) : Prop where
  slide : Relocation a.caller
  mapped : ∀ l : TPInt.Registered.Load (target os.profile), l.slide = a.caller.slide →
    ∀ pair ∈ TPInt.Registered.ranges l TPInt.X86_64.bytes Vlen.X86_64.bytes Vput.X86_64.bytes,
      let r : Region := ⟨pair.1,pair.2.length⟩
      r.Disjoint (a.b.scratch os.profile) ∧
      TPInt.Registered.Loaded a.initial.mem.read (exec a) pair.1 pair.2 ∧
      ∀ v, r.Contains v → ¬ Writable os.profile a.b v
  bodyValid : (Region.mk (a.b.child .integer) 318).Valid
  bodyApart : (Region.mk (a.b.child .integer) 318).Disjoint (a.b.scratch os.profile)
  widthValid : (Region.mk (TPInt.X86_64.widthBase (a.b.child .integer)) 53).Valid
  widthApart : (Region.mk (TPInt.X86_64.widthBase (a.b.child .integer)) 53).Disjoint (a.b.scratch os.profile)
  writerValid : (Region.mk (TPInt.X86_64.writerBase (a.b.child .integer)) Vput.X86_64.bytes.length).Valid
  writerApart : (Region.mk (TPInt.X86_64.writerBase (a.b.child .integer)) Vput.X86_64.bytes.length).Disjoint (a.b.scratch os.profile)
  text : ∀ m, resident a m →
    TPInt.X86_64.memoryImage (a.b.child .integer) m = TPInt.X86_64.bytes ∧
    TPInt.X86_64.widthImage (TPInt.X86_64.widthBase (a.b.child .integer)) m = Vlen.X86_64.bytes ∧
    Vput.X86_64.memoryImage (TPInt.X86_64.writerBase (a.b.child .integer)) m = Vput.X86_64.bytes
  widthCanonical : canonical (TPInt.X86_64.widthBase (a.b.child .integer)) = true
  widthMov : canonical ((TPInt.X86_64.widthBase (a.b.child .integer)) + 47) = true
  widthReturn : canonical (TPInt.X86_64.address (a.b.child .integer) 39) = true
  restore : canonical (TPInt.X86_64.address (a.b.child .integer) 303) = true
  writerCanonical : ∀ off ∈ Vput.X86_64.sites, canonical (TPInt.X86_64.address (TPInt.X86_64.writerBase (a.b.child .integer)) off) = true
  writerStart : canonical (TPInt.X86_64.writerBase (a.b.child .integer)) = true
  resume : ∀ i : Fin 3, canonical (TPInt.X86_64.address (a.b.child .integer) (TPInt.X86_64.writerSetupOffset i+39)) = true
  guard : ∀ i : Fin 3, canonical (TPInt.X86_64.address (a.b.child .integer) (TPInt.X86_64.writerSetupOffset i+45)) = true

structure Guest (os : OS) where
  call : Invocation os
  env : Environment call
  job : Input

def Admitted {os : OS} (l : Load os.profile) (g : Guest os) :=
  Loaded l g.call ∧ Inputs g.call.b (bytes g.call.initial.mem) g.job

abbrev CallLog := (TPInt.X86_64.RegisteredTarget.model .linux).Trace

def charge (log : CallLog) : Nat := (TPInt.X86_64.RegisteredTarget.model .linux).count log

def children {os : OS} (a : Invocation os) : Children Cpu where
  Log := CallLog
  run _ s t := TPInt.X86_64.Returned (a.b.child .integer) s t
  witness _ s t es := ∃ (k : Fin 6) (c : TPInt.X86_64.RegisteredTarget.Call (profile os)),
    c.s = s ∧ c.load.base = a.b.child .integer ∧ c.load.slide = a.caller.slide ∧
    c.load.edge.site = (a.calls k).linkedCall ∧ c.load.ret = continuation (a.calls k) ∧
    c.lease = loan os.profile a.b (exec a) ∧
    TPInt.Registered.Witness (TPInt.X86_64.RegisteredTarget.model (profile os)) c t es

end Quic.TPWrite.X86_64
