import Proofs.QuicOnFinRISCV64Resume

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


structure Held (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  slots : Slots p s t
  data : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt
  mac : collect (view p t).byteAt (slot s 14) 32 =
    (Quic.FinishedMac.reference (inputs (pointers base s) (count p s) (view p s).byteAt)).mac

def repairLog (base : Address) (s : RAMMachine) :=
  [touch base 66 true (part s 0) 8,
    touch base 70 true (part s 8) 8,
    touch base 74 true (part s 16) 8,
    touch base 78 true (part s 24) 8]

theorem recover (e : Entry p base s perm) (h : Resume p base s t) :
    ∃ u, Path base t (repairLog base s) u ∧ At p base s u 82 ∧ Held p base s u ∧
      HasWord u 19 (wire s) := by
  have f0 := h.pos
  have r0 := Restored.zero (tls s+616) (view p s).byteAt (view p t).byteAt
  have s0 := h.slots
  obtain ⟨p0,f1,s1,r1⟩ := repairWord e f0 h.tlsPtr s0 r0
    h.word0 (valid _ (by decide)) (by decide) (by decide) 616 site66
    (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp [observe,touch,part,offset,BitVec.add_assoc];exact value18 h.tlsPtr)
  obtain ⟨p1,f2,s2,r2⟩ := repairWord e f1 h.tlsPtr.stored s1 r1
    h.word1.stored (valid _ (by decide)) (by decide) (by decide) 624 site70
    (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp [observe,touch,part,offset,BitVec.add_assoc];exact value18 h.tlsPtr.stored)
  obtain ⟨p2,f3,s3,r3⟩ := repairWord e f2 h.tlsPtr.stored.stored s2 r2
    h.word2.stored.stored (valid _ (by decide)) (by decide) (by decide) 632 site74
    (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp [observe,touch,part,offset,BitVec.add_assoc];exact value18 h.tlsPtr.stored.stored)
  obtain ⟨p3,f4,s4,r4⟩ := repairWord e f3 h.tlsPtr.stored.stored.stored s3 r3
    h.word3.stored.stored.stored (valid _ (by decide)) (by decide) (by decide) 640 site78
    (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp [observe,touch,part,offset,BitVec.add_assoc];exact value18 h.tlsPtr.stored.stored.stored)
  obtain ⟨same,mac⟩ := recovered e.buffers r4 h.post
    (fun _ hi => outputIn e _ (inside (outputSpace e).bound hi))
  exact ⟨_,p0.trans (p1.trans (p2.trans p3)),f4,⟨h.sp.stored.stored.stored.stored,s4,same,mac⟩,h.arg.stored.stored.stored.stored⟩

end Quic.OnFin.RISCV64
