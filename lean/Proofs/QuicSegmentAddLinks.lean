import Expected.QuicSegmentAddLayout
import Proofs.QuicSegmentAddGeometry
import Proofs.QuicSegmentAddSite

namespace Quic.SegmentAdd.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers}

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
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

def callOffset (p : Profile) (k : Callee) : Nat :=
  match p, k with
  | .linuxRV, .alloc => 132
  | .linuxX86, .alloc | .windowsX86, .alloc | .macosX86, .alloc => 162
  | _, .alloc => 172

def Calls.load (c : Calls p) : Callee → Load p
  | .alloc => c.alloc

theorem actual_call (h : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    (c.load k).actualCall = b.entry + BitVec.ofNat 64 (callOffset p k) := by
  have pair : (c.load k).linkedCall = (linkMap p).entry + BitVec.ofNat 64 (callOffset p k) ∧
      (c.load k).slide = l.slide := by
    cases k
    · exact ⟨h.alloc.2.1.trans (by cases p <;> rfl), h.alloc.2.2⟩
  rw [(c.load k).callIdentity, pair.1, pair.2, loc.entry, l.entryIdentity, caller]
  ac_rfl

theorem resume (h : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    continuation (c.load k) =
      b.entry + BitVec.ofNat 64 (callOffset p k + p.callLength) := by
  rw [continuation, actual_call h loc caller, BitVec.ofNat_add, BitVec.add_assoc]

theorem return_sites (h : Resolved l c b) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) :
    (b.allocBuffers p).continuation = continuation c.alloc := by
  have two := resume h loc caller .alloc
  cases p <;> exact two.symm

theorem Geometry.resumeInside (g : Geometry p b) (k : Callee) :
    (b.code p).Contains (b.entry + BitVec.ofNat 64 (callOffset p k + p.callLength)) :=
  g.site (d := callOffset p k + p.callLength) (by
    change _ < (fetchImage p).length
    cases p <;> cases k <;> decide +kernel)

end Quic.SegmentAdd.Registered
