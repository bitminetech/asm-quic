import Expected.QuicCryptoOutContract
import Expected.QuicHistoryReserveLinked
import Proofs.QuicHeapAllocRegion

namespace Quic.CryptoOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HistoryReserve.Registered (displacement)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers}

def allocSite (p : Profile) : HeapAlloc.Registered.Edge :=
  let m := linkMap p
  ⟨m.allocEntry, m.alloc.site, m.alloc.call, m.alloc.resume⟩

theorem alloc_site (p : Profile) :
    allocSite p ∈ HeapAlloc.Registered.edges p := by
  cases p <;> exact List.mem_cons_self

theorem append_site (p : Profile) :
    (linkMap p).appendEntry = TlsAppend.alignedEntry p ∧
    (linkMap p).append.site ∈ TlsAppend.linkedCalls p := by
  cases p <;> exact ⟨rfl, List.mem_cons_self⟩

def decodes (p : Profile) (dest : Address) (e : Edge) : Bool :=
  e.call.length == p.callLength &&
    displacement p e.call == some (dest - e.site) &&
    !e.setup.isEmpty && !e.resume.isEmpty

theorem incoming (p : Profile) :
    (linkMap p).incoming.length = 10 ∧
    (linkMap p).incoming.all (decodes p (linkMap p).entry) = true := by
  cases p <;> decide +kernel

def Calls.load (c : Calls p) : Callee → Load p
  | .alloc => c.alloc
  | .append => c.append

def edge (p : Profile) : Callee → Edge
  | .alloc => (linkMap p).alloc
  | .append => (linkMap p).append

def target (p : Profile) : Callee → Address
  | .alloc => (linkMap p).allocEntry
  | .append => (linkMap p).appendEntry

theorem outgoing (p : Profile) (k : Callee) :
    let e := edge p k
    let text := e.setup ++ e.call ++ e.resume
    let d := callOffset p k - e.setup.length
    decodes p (target p k) e = true ∧ e.setup.length ≤ callOffset p k ∧
      d + text.length ≤ (image p).length ∧ ((image p).drop d).take text.length = text := by
  cases p <;> cases k <;> decide +kernel

theorem actual_call (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    (c.load k).actualCall = b.entry + BitVec.ofNat 64 (callOffset p k) := by
  have pair : (c.load k).linkedCall = (linkMap p).entry + BitVec.ofNat 64 (callOffset p k) ∧
      (c.load k).slide = l.slide := by
    cases k
    · exact ⟨h.alloc.2.1.trans (by cases p <;> rfl), h.alloc.2.2⟩
    · exact ⟨h.append.2.1.trans (by cases p <;> rfl), h.append.2.2⟩
  rw [(c.load k).callIdentity, pair.1, pair.2, loc.entry, l.entryIdentity, caller]
  ac_rfl

theorem resume (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (k : Callee) :
    continuation (c.load k) = b.resume p k := by
  rw [continuation, Buffers.resume, actual_call h loc caller, BitVec.ofNat_add, BitVec.add_assoc]

theorem Geometry.resumeInside (g : Geometry p b) (k : Callee) :
    (b.code p).Contains (b.resume p k) := by
  have valid := g.valid (b.code p) (by simp [Buffers.regions,Buffers.images])
  have small : callOffset p k + p.callLength + 1 ≤ (b.code p).size := by
    change _ ≤ (fetchImage p).length
    cases p <;> cases k <;> decide +kernel
  have eq := HeapAlloc.Registered.offset_nat valid (w := 1) small (by decide)
  unfold Region.Contains
  change _ ≤ ((b.code p).base + BitVec.ofNat 64 (callOffset p k + p.callLength)).toNat ∧
    ((b.code p).base + BitVec.ofNat 64 (callOffset p k + p.callLength)).toNat < _
  rw [eq]
  omega

end Quic.CryptoOut.Registered
