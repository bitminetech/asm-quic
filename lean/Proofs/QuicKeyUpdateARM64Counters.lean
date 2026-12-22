import Proofs.QuicKeyUpdateARM64Memory
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}


open Quic.TPWrite.ARM64.Access (store64)
open Quic.HkdfExtract (inside)

theorem Resident.word (r : Resident base s t) (e : Entry base s) {i : Nat} {z : Address}
    (allowed : Allowed i 8) (hi : i+8 ≤ 2024)
    (mem : u.mem = t.mem.write64 (field (pointers base s) i) z)
    (sp : u.sp = t.sp) (live : u.status = t.status) (owner : reg u 19 = reg t 19) :
    Resident base s u ∧ Change (bottom s) 1824 (pointers base s) i 8 t.mem.read8 u.mem.read8 := by
  have eq (a : Address) (off : ¬within (field (pointers base s) i) 8 a) :
      u.mem.cells a = t.mem.cells a := by
    rw [mem]
    apply write64_outside
    rintro j hj rfl
    exact off (inside (e.inputs.span hi (by decide)).bound hj)
  refine ⟨r.mutate e sp live owner ?_ (fun a _ w =>
    eq a (fun h => w (e.inputs.allow allowed (by decide) h))),?_⟩
  · rw [mem];exact store64 (Quic.TPWrite.ARM64.Access.keep _)
  · intro a _ off
    simp only [Memory.read8,eq a off]

theorem counters (e : Entry base s) {m n o q : Memory}
    (a : Change (bottom s) 1824 (pointers base s) 1992 8 m.read8 n.read8)
    (b : Change (bottom s) 1824 (pointers base s) 2016 8 n.read8 o.read8)
    (c : Change (bottom s) 1824 (pointers base s) 2000 8 o.read8 q.read8)
    (p : n.read64 (reg s 19+1992) = m.read64 (reg s 19+1992) ^^^ 1)
    (z : o.read64 (reg s 19+2016) = 0) (k : q.read64 (reg s 19+2000) = -1) :
    Counters (bottom s) 1824 (pointers base s) m.read8 q.read8 := by
  rw [wordRead,wordRead] at p
  rw [wordRead] at z k
  refine ⟨?_,k,?_,?_⟩
  · refine Eq.trans (c.wordEq e.inputs (j:=1992) (by decide) (by decide) (by decide)) ?_
    exact (b.wordEq e.inputs (j:=1992) (by decide) (by decide) (by decide)).trans p
  · exact (c.wordEq e.inputs (j:=2016) (by decide) (by decide) (by decide)).trans z
  · intro addr f w y
    have h₁ := e.inputs.loc (i:=1992) (by decide)
    have h₂ := e.inputs.loc (i:=2000) (by decide)
    change ¬within (field (pointers base s) 1992) 16 addr at w
    exact (c addr f (by unfold within at *;omega)).trans
      ((b addr f y).trans (a addr f (by unfold within at *;omega)))

#print axioms counters
end Quic.KeyUpdate.ARM64
