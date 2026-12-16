import Expected.QuicHandshakeCompleteARM64Local
import Expected.QuicHandshakeCompleteInput

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

abbrev OS := Quic.StreamDropRx.ARM64.OS
abbrev OS.profile : OS → Profile := Quic.StreamDropRx.ARM64.OS.profile

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  extent : Nat
  input : Input (bytes initial.mem)
    ⟨caller.actualEntry, reg initial 0, reg initial 1,
      initial.sp, reg initial 30, extent⟩

def buffers {os : OS} (a : Invocation os) : Buffers :=
  ⟨a.caller.actualEntry, reg a.initial 0, reg a.initial 1,
    a.initial.sp, reg a.initial 30, a.extent⟩

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  pc : a.initial.pc = load.actualEntry
  live : a.initial.status = .Running
  incoming : callerBinding load (buffers a) a.initial.mem.read8
  returning : reg a.initial 30 = continuation load
  wrapperImage : HasImage load.actualEntry a.initial.mem
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.sp.toNat % 16 = 0
  readable : ∀ v n, inside (buffers a).ram v n ∨ inside (buffers a).input v n ∨
    inside ((buffers a).stackRead os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside (buffers a).ram v n ∨
    inside ((buffers a).stackWrite os.profile) v n → a.initial.mem.canWrite v n = true

end Quic.HandshakeComplete.Machine.ARM64
