import Expected.QuicOnStreamWriteLayout
import Proofs.QuicOnStreamWriteGeometry

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers}

/-- These identities also check the instruction windows shared by the
    caller and the two child registrations with explicit incoming edges. -/
theorem lookup_site (p : Profile) : lookupSite p ∈ Lookup.Linked.sites p .stream ∧
    BitVec.ofNat 64 (lookupSite p).pc = (linkMap p).lookup.site ∧
    (lookupSite p).prefixBytes = (linkMap p).lookup.setup ∧
    (lookupSite p).op = (linkMap p).lookup.call := by
  cases p <;> exact ⟨List.mem_cons_self, rfl, rfl, rfl⟩

def allocSite (p : Profile) : HeapAlloc.Registered.Edge :=
  let m := linkMap p
  ⟨m.allocEntry, m.alloc.site, m.alloc.call,
    m.alloc.resume.take (match p with
      | .linuxArm | .macosArm | .windowsArm => 4
      | .linuxRV => 2
      | _ => 5)⟩

theorem alloc_site (p : Profile) :
    allocSite p ∈ HeapAlloc.Registered.edges p := by
  cases p <;> exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))

def resetSite (p : Profile) :=
  (StreamResetLocal.Registered.linkMap p).incoming.headD ([], ⟨0, [], []⟩)

theorem reset_site (p : Profile) :
    resetSite p ∈ (StreamResetLocal.Registered.linkMap p).incoming ∧
    (resetSite p).2.site = (linkMap p).reset.site ∧
    (resetSite p).1.flatMap Prod.snd = (linkMap p).reset.setup ∧
    (resetSite p).2.call = (linkMap p).reset.call ∧
    (resetSite p).2.next = (linkMap p).reset.resume := by
  cases p <;> exact ⟨List.mem_cons_self, rfl, rfl, rfl, rfl⟩

theorem Resolved.identities (h : Resolved l c b) :
    c.lookup.linkedEntry = Lookup.Linked.entry p .stream ∧
    c.lookup.linkedCall = BitVec.ofNat 64 (lookupSite p).pc ∧
    c.reset.linkedEntry = (StreamResetLocal.Registered.linkMap p).entry := by
  rw [h.lookup.1, h.lookup.2.1, h.reset.1]
  cases p <;> decide +kernel

def callOffset (p : Profile) (k : Callee) : Nat :=
  match p, k with
  | .linuxRV, .lookup => 34
  | .linuxRV, .alloc => 120
  | .linuxRV, .copy => 154
  | .linuxRV, .reset => 212
  | .linuxX86, .lookup | .windowsX86, .lookup | .macosX86, .lookup => 29
  | .linuxX86, .alloc | .windowsX86, .alloc | .macosX86, .alloc => 154
  | .linuxX86, .copy | .windowsX86, .copy | .macosX86, .copy => 210
  | .linuxX86, .reset | .windowsX86, .reset | .macosX86, .reset => 272
  | _, .lookup => 40
  | _, .alloc => 144
  | _, .copy => 188
  | _, .reset => 260

def Calls.load (c : Calls p) : Callee → Load p
  | .lookup => c.lookup
  | .alloc => c.alloc
  | .copy => c.copy
  | .reset => c.reset

theorem actual_call (h : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    (c.load k).actualCall = b.entry + BitVec.ofNat 64 (callOffset p k) := by
  have pair : (c.load k).linkedCall = (linkMap p).entry + BitVec.ofNat 64 (callOffset p k) ∧
      (c.load k).slide = l.slide := by
    cases k
    · exact ⟨h.lookup.2.1.trans (by cases p <;> rfl), h.lookup.2.2⟩
    · exact ⟨h.alloc.2.1.trans (by cases p <;> rfl), h.alloc.2.2⟩
    · exact ⟨h.copy.2.1.trans (by cases p <;> rfl), h.copy.2.2⟩
    · exact ⟨h.reset.2.1.trans (by cases p <;> rfl), h.reset.2.2⟩
  rw [(c.load k).callIdentity, pair.1, pair.2, loc.entry, l.entryIdentity, caller]
  ac_rfl

theorem resume (h : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    continuation (c.load k) =
      b.entry + BitVec.ofNat 64 (callOffset p k + p.callLength) := by
  rw [continuation, actual_call h loc caller, BitVec.ofNat_add, BitVec.add_assoc]

theorem return_sites (h : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) :
    (b.lookupBuffers p).ret = continuation c.lookup ∧
    (b.allocBuffers p).continuation = continuation c.alloc ∧
    (b.resetBuffers p).ret = continuation c.reset ∧
    ∀ x, (b.copyBuffers p x).returnPC = continuation c.copy := by
  have one := resume h loc caller .lookup
  have two := resume h loc caller .alloc
  have three := resume h loc caller .reset
  have four := resume h loc caller .copy
  exact ⟨(by cases p <;> exact one.symm), (by cases p <;> exact two.symm),
    (by cases p <;> exact three.symm), (by intro x; cases p <;> exact four.symm)⟩

end Quic.OnStreamWrite.Registered
