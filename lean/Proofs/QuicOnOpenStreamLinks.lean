import Expected.QuicOnOpenStreamLayout
import Proofs.QuicOnOpenStreamGeometry

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers}

/-- These identities also check the instruction windows shared by the
    caller and the two child registrations with explicit incoming edges. -/
theorem conn_site (p : Profile) : connSite p ∈ Lookup.Linked.sites p .connection ∧
    BitVec.ofNat 64 (connSite p).pc = (linkMap p).conn.site ∧
    (connSite p).prefixBytes = (linkMap p).conn.setup ∧
    (connSite p).op = (linkMap p).conn.call := by
  cases p <;> exact ⟨List.mem_cons_self, rfl, rfl, rfl⟩

/-- The allocator pins the first instruction at return. The x86 handler
    additionally pins the conditional branch consuming the test flags. -/
def newSite (p : Profile) : Edge :=
  let edge := (linkMap p).create
  { edge with resume := edge.resume.take (if p.stack = 8 then 2 else edge.resume.length) }

theorem create_site (p : Profile) :
    newSite p ∈ (StreamNew.Registered.linkMap p).incoming := by
  cases p <;> exact List.mem_cons_self

theorem Resolved.identities (h : Resolved l c) :
    c.conn.linkedEntry = Lookup.Linked.entry p .connection ∧
    c.conn.linkedCall = BitVec.ofNat 64 (connSite p).pc ∧
    c.create.linkedEntry = (StreamNew.Registered.linkMap p).entry ∧
    (c.assign.linkedEntry = AssignIDs.linkedEntry p ∧
      c.assign.linkedCall ∈ AssignIDs.linkedCalls p) ∧
    (c.action.linkedEntry = Action.Registered.linkedEntry p ∧
      c.action.linkedCall ∈ Action.Registered.linkedCalls p) := by
  rw [h.conn.1, h.conn.2.1, h.create.1, h.assign.1, h.assign.2.1, h.action.1, h.action.2.1]
  cases p <;> decide +kernel

def callOffset (p : Profile) (k : Callee) : Nat :=
  match p, k with
  | .linuxRV, .conn => 36
  | .linuxRV, .create => 72
  | .linuxRV, .assign => 86
  | .linuxRV, .action => 108
  | .linuxX86, .conn | .windowsX86, .conn | .macosX86, .conn => 28
  | .linuxX86, .create | .windowsX86, .create | .macosX86, .create => 84
  | .linuxX86, .assign | .windowsX86, .assign | .macosX86, .assign => 101
  | .linuxX86, .action | .windowsX86, .action | .macosX86, .action => 141
  | _, .conn => 44
  | _, .create => 96
  | _, .assign => 112
  | _, .action => 144

def Calls.load (c : Calls p) : Callee → Load p
  | .conn => c.conn
  | .create => c.create
  | .assign => c.assign
  | .action => c.action

theorem actual_call (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    (c.load k).actualCall = b.entry + BitVec.ofNat 64 (callOffset p k) := by
  have pair : (c.load k).linkedCall = (linkMap p).entry + BitVec.ofNat 64 (callOffset p k) ∧
      (c.load k).slide = l.slide := by
    cases k
    · exact ⟨h.conn.2.1.trans (by cases p <;> rfl), h.conn.2.2⟩
    · exact ⟨h.create.2.1.trans (by cases p <;> rfl), h.create.2.2⟩
    · exact ⟨h.assign.2.1.trans (by cases p <;> rfl), h.assign.2.2⟩
    · exact ⟨h.action.2.1.trans (by cases p <;> rfl), h.action.2.2⟩
  rw [(c.load k).callIdentity, pair.1, pair.2, loc.entry, l.entryIdentity, caller]
  ac_rfl

theorem resume (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    continuation (c.load k) =
      b.entry + BitVec.ofNat 64 (callOffset p k + p.callLength) := by
  rw [continuation, actual_call h loc caller, BitVec.ofNat_add, BitVec.add_assoc]

theorem return_sites (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) :
    (b.connBuffers p).ret = continuation c.conn ∧
    (b.newBuffers p).ret = continuation c.create := by
  have one := resume h loc caller .conn
  have two := resume h loc caller .create
  exact ⟨(by cases p <;> exact one.symm), (by cases p <;> exact two.symm)⟩

end Quic.OnOpenStream.Registered
