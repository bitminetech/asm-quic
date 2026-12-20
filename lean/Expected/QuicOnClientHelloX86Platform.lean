import Expected.QuicHeapAllocX86
import Expected.QuicOnClientHelloX86Engine
import Expected.QuicOnClientHelloRegions

namespace Quic.OnClientHello.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnClientHello.Registered
open Quic.TPRead.Registered (Valid readsImage context)

abbrev OS := Quic.HeapAlloc.X86_64.OS

structure Invocation (os : OS) where
  initial : Cpu
  caller : Load os.profile
  calls : Calls os.profile
  b : Buffers
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

structure Text {os : OS} (a : Invocation os) (m : Mem) : Prop where
  wrapper : readsImage m.read a.b.entry x86Image

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  link : Resolved load a.calls
  located : Located load a.calls a.b
  geometry : Geometry os.profile a.b
  pc : a.initial.rip = a.b.entry
  live : a.initial.ms = none
  stack : a.initial.regs.rsp = a.b.sp
  returning : a.initial.mem.readSize .q a.b.sp = a.b.ret
  start : a.initial.regs.rdi = a.b.start
  stop : a.initial.regs.rsi = a.b.stop
  connection : a.initial.regs.rbx = a.b.connection
  stateBase : a.initial.regs.r15 = a.b.stateBase
  tls : a.initial.regs.rbp = a.b.tls
  work : a.initial.regs.r14 = a.b.work
  server : (context (view (bytes a.initial.mem) a.b.connection)).server = true
  valid : Valid (view (bytes a.initial.mem) a.b.connection)
  direction : a.initial.flags.df = false
  incoming : callerBinding load a.b a.initial.mem.read
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → Text a m
  executable : ∀ v, Executable os.profile a.b v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical a.b.ret = true
  readable : ∀ v, Readable os.profile a.b v → a.readable v ∧ canonical v = true
  writable : ∀ v, Writable os.profile a.b v → a.writable v ∧ canonical v = true

end Quic.OnClientHello.X86_64
