import Expected.QuicOnStreamWriteX86Children
import Expected.QuicOnStreamWriteLayout

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

structure Text {os : OS} (a : Invocation os) (m : Mem) : Prop where
  wrapper : readsImage m.read a.b.entry x86Image
  lookup : lookupLoaded os.profile a.b m.read
  alloc : Quic.HeapAlloc.X86_64.HasImage a.b.alloc m
  copy : Quic.Copy.X86_64.HasImage a.b.copy m
  reset : readsImage m.read a.b.reset StreamResetLocal.Registered.x86Image
  drop : readsImage m.read a.b.drop StreamDrop.Registered.x86Image
  receive : readsImage m.read a.calls.nested.receiver.actualEntry StreamDropRx.Registered.x86Image
  release : Quic.HeapFree.X86_64.HasImage a.b.release m
  site : StreamResetLocal.Registered.Site (a.b.resetBuffers os.profile) a.calls.drop m.read
  receiver : StreamDrop.Registered.Window ((a.b.resetBuffers os.profile).drop os.profile)
    a.calls.nested.receiver m.read

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls a.b
  located : Located load a.calls a.b
  geometry : Geometry os.profile a.b
  input : Agrees a.b (bytes a.initial.mem) a.x
  pc : a.initial.rip = a.b.entry
  live : a.initial.ms = none
  stack : a.initial.regs.rsp = a.b.sp
  returning : a.initial.mem.readSize .q a.b.sp = a.b.ret
  event : a.initial.regs.rdi = a.b.event
  state : a.initial.regs.rsi = a.b.state
  direction : a.initial.flags.df = false
  incoming : callerBinding load a.b a.initial.mem.read
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → Text a m
  executable : ∀ v, Executable os.profile a.b v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical a.b.ret = true
  readable : ∀ v, Readable os.profile a.b v → a.readable v ∧ canonical v = true
  writable : ∀ v, Writable os.profile a.b v → a.writable v ∧ canonical v = true

end Quic.OnStreamWrite.X86_64
