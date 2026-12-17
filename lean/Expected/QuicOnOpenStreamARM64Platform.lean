import Expected.QuicOnOpenStreamARM64Children
import Expected.QuicOnOpenStreamLayout

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

structure Text {os : OS} (a : Invocation os) (m : Memory) : Prop where
  wrapper : HasImage a.b.entry m
  lookup : lookupLoaded os.profile a.b m.read8
  lookupImage : Quic.Lookup.ARM64.HasImage .connection a.b.lookup m
  slot : Quic.Slot.ARM64.HasImage a.b.slot m
  create : Quic.StreamNew.ARM64.HasImage a.b.create m
  allocation : Quic.AllocSlot.ARM64.HasImage a.b.alloc m
  connImage : Quic.ConnIndex.ARM64.HasImage a.b.connIndex m
  indexImage : Quic.StreamIndex.ARM64.HasImage a.b.streamIndex m
  assign : Quic.AssignIDs.ARM64.HasImage a.b.assign m
  action : Quic.Action.ARM64.HasImage a.b.action m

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
  event : reg a.initial 0 = a.b.event
  state : reg a.initial 1 = a.b.state
  actions : reg a.initial 2 = a.b.actions
  incoming : callerBinding load a.b a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  text : ∀ m : Memory, Immutable os.profile a.b m.read8 a.initial.mem.read8 →
    (∀ v, m.perm v = a.initial.mem.perm v) → Text a m
  executable : ∀ r ∈ a.b.images os.profile, ∀ v n, inside r v n →
    a.initial.mem.canExec v n = true
  readable : ∀ v n, inside a.b.input v n ∨ inside a.b.arena v n ∨ inside a.b.list v n ∨
    inside (a.b.stack os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside a.b.arena v n ∨ inside a.b.list v n ∨
    inside (a.b.scratch os.profile) v n → a.initial.mem.canWrite v n = true

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) State where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  input := Invocation.x
  children := children
  loaded := Loaded
  memory _ s := bytes s.mem
  status := fun s => reg s 0
  abi := fun a r => r.pc = a.b.ret ∧ r.sp = a.initial.sp ∧
    r.status = .Running ∧ r.vregs = a.initial.vregs ∧ r.tpidrEl0 = a.initial.tpidrEl0 ∧
    r.fpsr = a.initial.fpsr ∧
    (∀ j : BitVec 5, 18 ≤ j.toNat → r.regs.read j = a.initial.regs.read j) ∧
    ∀ v, r.mem.perm v = a.initial.mem.perm v

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.OnOpenStream.ARM64
