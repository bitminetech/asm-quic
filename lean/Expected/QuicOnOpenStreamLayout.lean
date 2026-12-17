import Expected.QuicOnOpenStreamMachine

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

structure Located {p : Profile} (l : Load p) (c : Calls p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  lookup : b.lookup = c.conn.actualEntry
  slot : b.slot = c.slot.actualEntry
  create : b.create = c.create.actualEntry
  alloc : b.alloc = c.nested.alloc.actualEntry
  connIndex : b.connIndex = c.nested.conn.actualEntry
  streamIndex : b.streamIndex = c.nested.index.actualEntry
  assign : b.assign = c.assign.actualEntry
  action : b.action = c.action.actualEntry
  returning : b.ret = continuation l

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.input.Contains v ∨ b.arena.Contains v ∨ b.list.Contains v ∨ (b.stack p).Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.arena.Contains v ∨ b.list.Contains v ∨ (b.scratch p).Contains v

def Executable (p : Profile) (b : Buffers) (v : Address) :=
  ∃ r ∈ b.images p, r.Contains v

def Immutable (p : Profile) (b : Buffers) (read prior : Address → BitVec 8) :=
  ∀ v, Executable p b v → read v = prior v

def connSite (p : Profile) : StreamLost.Linked.Incoming :=
  ((Lookup.Linked.sites p .connection).filter fun e =>
    BitVec.ofNat 64 e.pc == (linkMap p).conn.site).headD ⟨0, [], [], []⟩

def lookupLoaded (p : Profile) (b : Buffers) (read : Address → BitVec 8) :=
  let e := connSite p
  Lookup.Holds read ((b.connBuffers p).incoming p e).base e.window ∧
  Lookup.Holds read b.lookup (Lookup.Linked.text p .connection) ∧
  Lookup.Holds read b.slot (Slot.Registered.image p)

end Quic.OnOpenStream.Registered
