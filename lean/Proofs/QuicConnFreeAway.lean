import Proofs.QuicStreamFreeDeterminism
import Proofs.QuicStreamFreeNested

namespace Quic.ConnFree

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (Buffers Resolved linkMap)
open Quic.Put24.Contract (Load Profile)

structure Gap (p : Buffers) : Prop where
  heap : 240 < (p.entry - p.heapEntry).toNat
  conn : 240 < (p.entry - p.connEntry).toNat
  slot : 240 < (p.entry - p.slotEntry).toNat
  index : 240 < (p.entry - p.indexEntry).toNat

theorem gap {profile : Profile} {load : Load profile} {calls : StreamFree.Registered.Calls profile}
    {p : Buffers} (r : Resolved load calls) (entry : load.linkedEntry = (linkMap profile).entry)
    (pc : p.entry = load.actualEntry) (heap : p.heapEntry = calls.send.actualEntry)
    (conn : p.connEntry = calls.conn.actualEntry) (slot : p.slotEntry = calls.slot.actualEntry)
    (index : p.indexEntry = calls.index.actualEntry) : Gap p := by
  have cancel (x y z : Address) : x + z - (y + z) = x - y := by bv_omega
  constructor
  · rw [pc, heap, load.entryIdentity, calls.send.entryIdentity, r.send.2.2, entry, r.send.1,
      cancel]
    cases profile <;> decide +kernel
  · rw [pc, conn, load.entryIdentity, calls.conn.entryIdentity, r.conn.2.2, entry, r.conn.1,
      cancel]
    cases profile <;> decide +kernel
  · rw [pc, slot, load.entryIdentity, calls.slot.entryIdentity, r.slot.2.2, entry, r.slot.1,
      cancel]
    cases profile <;> decide +kernel
  · rw [pc, index, load.entryIdentity, calls.index.entryIdentity, r.index.2.2, entry, r.index.1,
      cancel]
    cases profile <;> decide +kernel

def Avoid (p : Buffers) (es : List Event) := ∀ e ∈ es, e.pc ≠ p.entry

variable {p : Buffers} {as bs : List Event} {e : Event}

theorem Avoid.nil : Avoid p [] := by simp [Avoid]

theorem Avoid.append (a : Avoid p as) (b : Avoid p bs) : Avoid p (as ++ bs) :=
  fun e hit => (List.mem_append.mp hit).elim (a e) (b e)

theorem Avoid.cons (ne : e.pc ≠ p.entry) (h : Avoid p as) : Avoid p (e :: as) := by
  intro event hit
  rcases List.mem_cons.mp hit with rfl | mem
  · exact ne
  · exact h event mem

theorem Avoid.localStep (base : Address) {d : Nat} (ok : 0 < d ∧ d < 2^64) :
    base + BitVec.ofNat 64 d ≠ base := by
  intro equal
  have val := StreamFree.Registered.site_offset (base := base) ok.2
  rw [equal, BitVec.sub_self] at val
  change 0 = d at val
  omega

theorem Gap.step {a : Address} (far : 240 < (p.entry - a).toNat) {d : Nat} (ok : d ≤ 240) :
    a + BitVec.ofNat 64 d ≠ p.entry := by
  intro eq
  rw [← eq, StreamFree.Registered.site_offset (by omega)] at far
  omega

theorem Gap.heapStep (g : Gap p) {address : Address} {n w : Nat}
    (bound : n ≤ 240) (hit : inside ⟨p.heapEntry, n⟩ address w) : address ≠ p.entry := by
  intro eq
  subst address
  change p.heapEntry.toNat ≤ p.entry.toNat ∧ p.entry.toNat + w ≤ p.heapEntry.toNat + n at hit
  have := g.heap
  rw [BitVec.toNat_sub_of_le (by exact hit.1)] at this
  omega

end Quic.ConnFree
