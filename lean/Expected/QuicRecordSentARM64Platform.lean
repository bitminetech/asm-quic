import Expected.QuicRecordSentARM64Children
import Expected.QuicRecordSentLayout

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordSent.Registered

structure Text {os : OS} (a : Invocation os) (m : Memory) : Prop where
  wrapper : HasImage a.b.entry m
  linked : readsImage m.read8 a.b.entry (fetchImage os.profile)
  record : Quic.RecordAt.ARM64.HasImage a.b.record m
  copy : Quic.Copy.ARM64.HasImage a.b.copy m
  space : Quic.Space.ARM64.HasImage a.b.space m
  timer : SetLossTimer.RFC9002.ARM64.HasImage a.b.timer m
  period : PTOPeriodUncapped.ARM64.HasImage a.b.period m
  binding : SetLossTimer.RFC9002.Registered.Binding a.calls.timer m.read8
    (fun v => m.canExec v 1 = true)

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
  request : reg a.initial 1 = a.b.request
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

end Quic.RecordSent.ARM64
