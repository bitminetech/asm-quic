import Proofs.QuicOnLossTimerStack
import Expected.QuicHistoryReserveLinked
import Proofs.QuicHeapAllocRegion

namespace Quic.OnLossTimer.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HistoryReserve.Registered (displacement)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {p : Profile} {l : Load p} {c : Calls p} {b : Buffers}

def decodes (p : Profile) (dest : Address) (e : Edge) : Bool :=
  e.call.length == p.callLength &&
    displacement p e.call == some (dest - e.site) &&
    !e.setup.isEmpty && !e.resume.isEmpty


theorem incoming (p : Profile) :
    decodes p (linkMap p).entry (linkMap p).incoming = true := by
  cases p <;> decide +kernel

def callOffset (p : Profile) (i : Fin 10) :=
  ((callSite p i).edge.site - (linkMap p).entry).toNat

def Buffers.resume (b : Buffers) (p : Profile) (i : Fin 10) :=
  b.entry + BitVec.ofNat 64 (callOffset p i + p.callLength)

theorem each_site (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  omega

theorem outgoing (p : Profile) (i : Fin 10) :
    let k := callSite p i
    let e := k.edge
    let text := e.setup ++ e.call ++ e.resume
    let d := callOffset p i - e.setup.length
    decodes p k.entry e = true ∧ e.setup.length ≤ callOffset p i ∧
      d + text.length ≤ (image p).length ∧ ((image p).drop d).take text.length = text := by
  rcases each_site i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases p <;> decide +kernel

theorem actual_call (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (i : Fin 10) :
    (c i).actualCall = b.entry + BitVec.ofNat 64 (callOffset p i) := by
  rw [(c i).callIdentity, (h i).2.1, (h i).2.2, loc.entry, l.entryIdentity, caller, callOffset,
    BitVec.ofNat_toNat]
  bv_omega

theorem destination (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (i : Fin 10) :
    b.child (callSite p i).kind = b.entry + ((callSite p i).entry - (linkMap p).entry) := by
  rw [loc.child, (c i).entryIdentity, (h i).1, (h i).2.2, loc.entry, l.entryIdentity, caller]
  bv_omega

theorem resume (h : Resolved l c) (loc : Located l c b)
    (caller : l.linkedEntry = (linkMap p).entry) (i : Fin 10) :
    continuation (c i) = b.resume p i := by
  rw [continuation, Buffers.resume, actual_call h loc caller, BitVec.ofNat_add, BitVec.add_assoc]

theorem Geometry.resumeInside (g : Geometry p b) (i : Fin 10) :
    (b.code p).Contains (b.resume p i) := by
  have valid := g.code
  have small : callOffset p i + p.callLength + 1 ≤ (b.code p).size := by
    change _ ≤ (fetchImage p).length
    rcases each_site i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases p <;> decide +kernel
  have eq := HeapAlloc.Registered.offset_nat valid (w := 1) small (by decide)
  unfold Region.Contains
  change _ ≤ ((b.code p).base + BitVec.ofNat 64 (callOffset p i + p.callLength)).toNat ∧
    ((b.code p).base + BitVec.ofNat 64 (callOffset p i + p.callLength)).toNat < _
  rw [eq]
  omega

end Quic.OnLossTimer.Registered
