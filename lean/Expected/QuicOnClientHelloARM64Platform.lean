import Expected.QuicHeapAllocARM64
import Expected.QuicOnClientHelloARM64Engine
import Expected.QuicOnClientHelloRegions

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnClientHello.Registered
open Quic.TPRead.Registered (Valid readsImage context)

abbrev OS := Quic.HeapAlloc.ARM64.OS

structure Invocation (os : OS) where
  initial : Arm64.State
  caller : Load os.profile
  calls : Calls os.profile
  b : Buffers

structure Text {os : OS} (a : Invocation os) (m : Memory) : Prop where
  wrapper : HasImage a.b.entry m
  linked : readsImage m.read8 a.b.entry (fetchImage os.profile)

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls
  located : Located load a.calls a.b
  geometry : Geometry os.profile a.b
  pc : a.initial.pc = a.b.entry
  live : a.initial.status = .Running
  stack : a.initial.sp = a.b.sp
  returning : reg a.initial 30 = a.b.ret
  start : reg a.initial 0 = a.b.start
  stop : reg a.initial 1 = a.b.stop
  connection : reg a.initial 19 = a.b.connection
  stateBase : reg a.initial 27 = a.b.stateBase
  tls : reg a.initial 20 = a.b.tls
  work : reg a.initial 28 = a.b.work
  server : (context (view (bytes a.initial.mem) a.b.connection)).server = true
  valid : Valid (view (bytes a.initial.mem) a.b.connection)
  incoming : callerBinding load a.b a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ v n, inside (a.b.code os.profile) v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, inside a.b.record v n ∨ inside a.b.input v n ∨
    inside (a.b.stack os.profile) v n ∨ inside a.b.staging v n ∨
    inside a.b.session v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside a.b.record v n ∨
    inside (a.b.scratch os.profile) v n ∨ inside a.b.staging v n ∨
    inside a.b.session v n → a.initial.mem.canWrite v n = true

end Quic.OnClientHello.ARM64
