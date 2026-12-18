import Expected.QuicOnStreamWriteARM64Children
import Expected.QuicOnStreamWriteLayout

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

structure Text {os : OS} (a : Invocation os) (m : Memory) : Prop where
  wrapper : HasImage a.b.entry m
  lookup : lookupLoaded os.profile a.b m.read8
  lookupImage : Quic.Lookup.ARM64.HasImage .stream a.b.lookup m
  slot : Quic.Slot.ARM64.HasImage a.b.slot m
  linked : readsImage m.read8 a.b.entry (fetchImage os.profile)
  alloc : Quic.HeapAlloc.ARM64.HasImage a.b.alloc m
  copy : Quic.Copy.ARM64.HasImage a.b.copy m
  reset : Quic.StreamResetLocal.ARM64.HasImage a.b.reset m
  drop : Quic.StreamDrop.ARM64.HasImage a.b.drop m
  receive : Quic.StreamDropRx.ARM64.HasImage a.calls.nested.receiver.actualEntry m
  release : Quic.HeapFree.ARM64.HasImage a.b.release m
  site : StreamResetLocal.Registered.Site (a.b.resetBuffers os.profile) a.calls.drop m.read8
  receiver : StreamDrop.Registered.Window ((a.b.resetBuffers os.profile).drop os.profile)
    a.calls.nested.receiver m.read8

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls a.b
  located : Located load a.calls a.b
  geometry : Geometry os.profile a.b
  input : Agrees a.b (bytes a.initial.mem) a.x
  pc : a.initial.pc = a.b.entry
  live : a.initial.status = .Running
  stack : a.initial.sp = a.b.sp
  returning : reg a.initial 30 = a.b.ret
  event : reg a.initial 0 = a.b.event
  state : reg a.initial 1 = a.b.state
  incoming : callerBinding load a.b a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ r ∈ a.b.images os.profile, ∀ v n, inside r v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, inside a.b.input v n ∨ inside a.b.arena v n ∨
    inside (a.b.stack os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside a.b.arena v n ∨
    inside (a.b.scratch os.profile) v n → a.initial.mem.canWrite v n = true

end Quic.OnStreamWrite.ARM64
