import Proofs.QuicCheckEventGeometry

namespace Quic.CheckEvent
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte member disp)
open Quic.Put24.Contract (Profile Load)
variable {p : Profile} {d : Data p} {i j n : Nat}

structure Window (d : Data p) (i j n : Nat) where
  child : Link p d.a d.l
  chosen : child.nested = d.datagram.nested ∨ child.nested = d.dial.nested
  call : child.nested.actualCall = atByte d.a.entry j
  alignment : i % 8 = 0
  size : i+32 ≤ d.a.count
  positive : 0 < n
  room : j+n ≤ (d.a.code p).size

namespace Window
variable (w : Window d i j n)
include w

theorem inputNat : (atByte d.a.event i).toNat = d.a.event.toNat+i := by
  have a : d.a.event.toNat + d.a.count ≤ 2^64 := d.event
  have := w.size
  exact disp (by omega)

theorem aligned : (atByte d.a.event i).toNat % 8 = 0 := by
  rw [w.inputNat]
  have := d.aligned.1
  have := w.alignment
  omega

theorem extent : (Region.mk (atByte d.a.event i) 32).Valid := by
  have a : d.a.event.toNat + d.a.count ≤ 2^64 := d.event
  have := w.size
  change (atByte d.a.event i).toNat + 32 ≤ 2^64
  rw [w.inputNat];omega

theorem subset {x : Address} (mem : (Region.mk (atByte d.a.event i) 32).Contains x) :
    d.a.bytes.Contains x := by
  change (atByte d.a.event i).toNat ≤ x.toNat ∧ x.toNat < (atByte d.a.event i).toNat + 32 at mem
  rw [w.inputNat] at mem
  have := w.size
  change d.a.event.toNat ≤ x.toNat ∧ x.toNat < d.a.event.toNat+d.a.count
  omega

theorem dataApart : d.a.result.Disjoint ⟨atByte d.a.event i,32⟩ :=
  fun _ out mem => d.disjoint _ (by simp) _ (w.subset mem) out

theorem callNat : w.child.nested.actualCall.toNat = d.a.entry.toNat+j := by
  have a : d.a.entry.toNat + (d.a.code p).size ≤ 2^64 :=
    (d.text (d.a.code p) (by simp)).1
  have := w.room
  rw [w.call]
  have := w.positive
  exact disp (by omega)

theorem callerValid : (Region.mk w.child.nested.actualCall n).Valid := by
  have a : d.a.entry.toNat + (d.a.code p).size ≤ 2^64 :=
    (d.text (d.a.code p) (by simp)).1
  have := w.room
  change w.child.nested.actualCall.toNat+n ≤ 2^64
  rw [w.callNat];omega

theorem inCaller {x : Address} (mem : (Region.mk w.child.nested.actualCall n).Contains x) :
    (d.a.code p).Contains x := by
  change w.child.nested.actualCall.toNat ≤ x.toNat ∧ x.toNat < w.child.nested.actualCall.toNat+n at mem
  rw [w.callNat] at mem
  have := w.room
  change d.a.entry.toNat ≤ x.toNat ∧ x.toNat < d.a.entry.toNat+(d.a.code p).size
  omega

theorem callerApart : d.a.result.Disjoint ⟨w.child.nested.actualCall,n⟩ :=
  fun _ out mem => (d.text _ (by simp)).2.1 _ (w.inCaller mem) out

theorem family : CanRead p d.a (atByte d.a.event i) 8 :=
  fieldRead d (i := i) (by have := w.size;omega) w.alignment

theorem port : CanRead p d.a (atByte d.a.event i+8) 8 := by
  have := w.size
  have := w.alignment
  rw [show atByte d.a.event i+8 = atByte d.a.event (i+8) by
    simp [atByte,BitVec.ofNat_add,BitVec.add_assoc]]
  exact fieldRead d (i := i+8) (by omega) (by omega)

theorem readable (k : Nat) (hk : k < 32) :
    d.loan.readable (atByte (atByte d.a.event i) k) :=
  (d.reads _ (by simp) _ (w.subset (member w.extent (i := k) hk))).1

end Window
end Quic.CheckEvent
