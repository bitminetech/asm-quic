import Expected.QuicDiscardSpaceX86TimerEnv
import Expected.QuicRecordSentX86Children
import Expected.QuicRecordSentLayout

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordSent.Registered

structure Text {os : OS} (a : Invocation os) (m : Mem) : Prop where
  wrapper : readsImage m.read a.b.entry x86Image
  record : Quic.RecordAt.X86_64.memoryImage a.b.record m = Quic.RecordAt.X86_64.byteImage
  copy : Quic.Copy.X86_64.HasImage a.b.copy m
  space : Quic.Space.X86_64.memoryImage a.b.space m = Space.Registered.image .linuxX86
  timer : SetLossTimer.RFC9002.X86_64.memoryImage a.b.timer m = SetLossTimer.RFC9002.X86_64.image
  period : PTOPeriodUncapped.X86_64.memoryImage a.b.period m = PTOPeriodUncapped.X86_64.byteImage
  binding : SetLossTimer.RFC9002.Registered.Binding a.calls.timer m.read a.executable

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls
  located : Located load a.calls a.b
  geometry : Geometry os.profile a.b
  input : Agrees a.b (bytes a.initial.mem) a.x
  pc : a.initial.rip = a.b.entry
  live : a.initial.ms = none
  stack : a.initial.regs.rsp = a.b.sp
  returning : a.initial.mem.readSize .q a.b.sp = a.b.ret
  state : a.initial.regs.rdi = a.b.state
  request : a.initial.regs.rsi = a.b.request
  direction : a.initial.flags.df = false
  incoming : callerBinding load a.b a.initial.mem.read
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → Text a m
  executable : ∀ v, Executable os.profile a.b v → a.executable v ∧ canonical v = true
  targets : DiscardSpace.Machine.X86_64.TimerTargets a.b.timer (a.b.timerRet os.profile)
  canonicalReturn : canonical a.b.ret = true
  readable : ∀ v, Readable os.profile a.b v → a.readable v ∧ canonical v = true
  writable : ∀ v, Writable os.profile a.b v → a.writable v ∧ canonical v = true

end Quic.RecordSent.X86_64
