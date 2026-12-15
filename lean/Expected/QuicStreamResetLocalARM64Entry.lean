import Expected.QuicStreamResetLocalARM64Machine
import Expected.QuicStreamResetLocalContract

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

abbrev OS := Quic.StreamDrop.ARM64.OS
abbrev OS.profile : OS → Profile := Quic.StreamDrop.ARM64.OS.profile

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  callee : Load os.profile
  heapLoad : Load os.profile
  args : Buffers
  input : Input (bytes initial.mem) args

abbrev buffers {os : OS} (a : Invocation os) := a.args

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  sp : a.initial.sp = (buffers a).sp
  arg0 : reg a.initial 0 = (buffers a).state
  arg1 : reg a.initial 1 = (buffers a).offset
  arg2 : reg a.initial 2 = (buffers a).error
  ret : (buffers a).ret = continuation load
  pc : a.initial.pc = load.actualEntry
  live : a.initial.status = .Running
  link : Links load a.callee a.heapLoad (buffers a)
  incoming : callerBinding load (buffers a) a.initial.mem.read8
  returning : reg a.initial 30 = continuation load
  wrapperImage : HasImage load.actualEntry a.initial.mem
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.sp.toNat % 16 = 0
  readable : ∀ v n, inside (buffers a).stateRegion v n ∨ inside (buffers a).offsetRegion v n ∨ inside (buffers a).errorRegion v n ∨
    inside ((buffers a).stackRead os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside (buffers a).stateRegion v n ∨
    inside (buffers a).stackWrite v n → a.initial.mem.canWrite v n = true

end Quic.StreamResetLocal.ARM64
