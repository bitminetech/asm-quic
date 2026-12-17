import Expected.QuicOnOpenStreamX86Children
import Expected.QuicOnOpenStreamLayout

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

structure Text {os : OS} (a : Invocation os) (m : Mem) : Prop where
  wrapper : readsImage m.read a.b.entry x86Image
  lookup : lookupLoaded os.profile a.b m.read
  create : readsImage m.read a.b.create StreamNew.Registered.x86Image
  allocation : Quic.AllocSlot.X86_64.HasImage a.b.alloc m
  connImage : Quic.ConnIndex.X86_64.memoryImage a.b.connIndex m =
    Quic.ConnIndex.Registered.image os.profile
  indexImage : Quic.StreamIndex.X86_64.memoryImage a.b.streamIndex m =
    Quic.StreamIndex.Registered.image os.profile
  assign : Quic.AssignIDs.X86_64.HasImage a.b.assign m
  action : ∀ i < Quic.Action.Registered.imageX86.length,
    m.read (a.b.action + BitVec.ofNat 64 i) = Quic.Action.Registered.imageX86[i]!.toBitVec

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
  event : a.initial.regs.rdi = a.b.event
  state : a.initial.regs.rsi = a.b.state
  actions : a.initial.regs.rdx = a.b.actions
  direction : a.initial.flags.df = false
  incoming : callerBinding load a.b a.initial.mem.read
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  text : ∀ m : Mem, Immutable os.profile a.b m.read a.initial.mem.read → Text a m
  executable : ∀ v, Executable os.profile a.b v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical a.b.ret = true
  readable : ∀ v, Readable os.profile a.b v → a.readable v ∧ canonical v = true
  writable : ∀ v, Writable os.profile a.b v → a.writable v ∧ canonical v = true

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) Cpu where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  input := Invocation.x
  children := children
  loaded := Loaded
  memory _ s := bytes s.mem
  status := fun s => s.regs.rax
  abi := fun a r => r.rip = a.b.ret ∧ r.regs.rsp = a.initial.regs.rsp + 8 ∧ r.ms = none ∧
    (∀ j, Quic.HeapFree.X86_64.preserved j → r.regs.get j = a.initial.regs.get j) ∧
    Quic.HeapFree.X86_64.ambient r = Quic.HeapFree.X86_64.ambient a.initial

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.OnOpenStream.X86_64
