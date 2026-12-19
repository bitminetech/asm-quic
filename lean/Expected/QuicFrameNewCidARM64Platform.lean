import Expected.QuicFrameNewCidARM64Engine
import Expected.QuicFrameNewCidLayout
import Expected.QuicStreamFindARM64
import Expected.QuicStreamNewARM64Complete

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameNewCid.Registered

abbrev OS := Quic.StreamNew.ARM64.OS

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  b : Buffers
  input : Resources b (bytes initial.mem)

structure Text {os : OS} (a : Invocation os) (m : Memory) : Prop where
  wrapper : HasImage a.b.entry m
  linked : readsImage m.read8 a.b.entry (fetchImage os.profile)

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  located : Located load a.b
  geometry : Geometry os.profile a.b
  pc : a.initial.pc = a.b.entry
  live : a.initial.status = .Running
  stack : a.initial.sp = a.b.sp
  returning : reg a.initial 30 = a.b.ret
  state : reg a.initial 0 = a.b.state
  packet : reg a.initial 2 = a.b.packet
  output : reg a.initial 3 = a.b.output
  request : reg a.initial 1 = a.b.request
  incoming : callerBinding load a.b a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ r ∈ [a.b.code os.profile], ∀ v n, inside r v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, inside a.b.input v n ∨ inside (a.b.stack os.profile) v n → a.initial.mem.canRead v n = true
  payload : ∀ v n, inside a.b.source v n → a.initial.mem.canRead v n = true
  arenaRead : ∀ v n, inside a.b.arena v n → a.initial.mem.canRead v n = true
  arenaWrite : ∀ v n, inside a.b.arena v n → a.initial.mem.canWrite v n = true
  writable : ∀ v n, inside a.b.answer v n ∨ inside (a.b.scratch os.profile) v n → a.initial.mem.canWrite v n = true

end Quic.FrameNewCid.ARM64
