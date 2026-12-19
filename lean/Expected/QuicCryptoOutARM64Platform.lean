import Expected.QuicCryptoOutARM64Children
import Expected.QuicCryptoOutRegions

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CryptoOut.Registered

structure Text {os : OS} (a : Invocation os) (m : Memory) : Prop where
  wrapper : HasImage a.b.entry m
  linked : readsImage m.read8 a.b.entry (fetchImage os.profile)
  alloc : Quic.HeapAlloc.ARM64.HasImage a.b.alloc m

  prefixCode : ∀ i : Fin TlsAppend.ARM64.prefixWords.length,
    let v := TlsAppend.ARM64.site a.b.append i.val
    v.toNat % 4 = 0 ∧ m.canExec v 4 = true ∧ m.read32 v = TlsAppend.ARM64.prefixWords[i.val]
  bodyCode : TlsAppend.ARM64.Image (TlsAppend.atOffset a.b.append 8) m

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls
  located : Located load a.calls a.b
  geometry : Geometry os.profile a.b
  input : Agrees a.b (bytes a.initial.mem) a.x
  pc : a.initial.pc = a.b.entry
  live : a.initial.status = .Running
  stack : a.initial.sp = a.b.sp
  returning : reg a.initial 30 = a.b.ret
  state : reg a.initial 0 = a.b.state
  msg : reg a.initial 1 = a.b.msg
  args : reg a.initial 2 = a.b.args
  incoming : callerBinding load a.b a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ r ∈ a.b.images os.profile, ∀ v n, inside r v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, inside a.b.input v n ∨ inside a.b.source v n ∨ inside a.b.arena v n ∨
    inside (a.b.stack os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside a.b.arena v n ∨
    inside (a.b.scratch os.profile) v n → a.initial.mem.canWrite v n = true

end Quic.CryptoOut.ARM64
