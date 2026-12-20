import Expected.QuicHeapAllocARM64
import Expected.QuicStreamFrameARM64Engine
import Expected.QuicStreamFrameRegions

namespace Quic.StreamFrame.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFrame.Registered
open Quic.TPRead.Registered (readsImage)

abbrev OS := Quic.HeapAlloc.ARM64.OS

structure Invocation (os : OS) where
  initial : Arm64.State
  caller : Load os.profile
  calls : Calls os.profile
  b : Buffers
  publicHeader : Nat → Prop
  payloadLoan : Nat → Prop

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
  arenaArg : reg a.initial 0 = a.b.arena
  streamArg : reg a.initial 1 = a.b.stream
  requestArg : reg a.initial 2 = a.b.request
  packetArg : reg a.initial 3 = a.b.packet
  outputArg : reg a.initial 4 = a.b.output
  reportArg : reg a.initial 5 = a.b.report
  fields : Inputs a.b a.initial.mem.read64
  ownership : Loans os.profile a.b a.initial.mem.read64 a.publicHeader a.payloadLoan
  incoming : callerBinding load a.b a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ v n, inside (a.b.code os.profile) v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, reads os.profile a.b v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, writes os.profile a.b v n → a.initial.mem.canWrite v n = true

end Quic.StreamFrame.ARM64
