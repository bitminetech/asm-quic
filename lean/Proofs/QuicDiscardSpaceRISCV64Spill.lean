import Proofs.QuicDiscardSpaceRISCV64Bytes
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.HeapAlloc (Write)
open Quic.StreamDrop (readLE_agree)

def MemoryFrame (allow : Address → Prop) (before final : Bytes) :=
  ∀ v, ¬ allow v → final v.toNat = before v.toNat

theorem MemoryFrame.trans {allow : Address → Prop} {m n t : Bytes} (h : MemoryFrame allow m n)
    (k : MemoryFrame allow n t) : MemoryFrame allow m t :=
  fun v out => (k v out).trans (h v out)

theorem MemoryFrame.weaken {allow more : Address → Prop} {m n : Bytes} (h : MemoryFrame allow m n)
    (le : ∀ v, allow v → more v) : MemoryFrame more m n :=
  fun v out => h v fun hit => out (le v hit)

theorem MemoryFrame.store (m : Bytes) {r : Region} (v w : Address) (fit : inside r v 8) :
    MemoryFrame r.Contains m (written m v w) := by
  intro x outside
  rcases fit with ⟨lo,hi⟩
  unfold written Write.apply
  dsimp only
  rw [if_neg (by unfold Region.Contains at outside; omega)]

theorem MemoryFrame.state {m n : Bytes} (h : MemoryFrame (p.stackWrite .linuxRV).Contains m n)
    (geo : Geometry .linuxRV p) : ∀ i < p.extent, stateBytes n p i = stateBytes m p i := by
  intro i lt
  have fit : i+1 ≤ p.extent := lt
  have eq : (ptr p i).toNat = p.state.toNat + i := offset_nat geo.stateValid fit (by decide : 0 < 1)
  have mem : p.ram.Contains (ptr p i) := by
    change p.state.toNat ≤ (ptr p i).toNat ∧ (ptr p i).toNat < p.state.toNat+p.extent
    omega
  unfold stateBytes
  rw [← eq]
  exact h _ (geo.stateApart _ mem)

theorem MemoryFrame.stack {m n : Bytes} (h : MemoryFrame p.ram.Contains m n)
    (geo : Geometry .linuxRV p) {d : Nat} (fit : d+8 ≤ 128) :
    wordAt n (slot p d) = wordAt m (slot p d) := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro j hj
  have inside := offset_in geo.stackValid (geo.stack_read (stackFit geo fit).1) hj
  have endFit := (stackFit geo fit).2.2
  have nat : (slot p d+BitVec.ofNat 64 j).toNat = (slot p d).toNat+j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [← nat]
  exact h _ fun state => geo.stateApart _ state inside

theorem slotKeep (geo : Geometry .linuxRV p) (m : Bytes) (d j : Nat)
    (fit : d+8 ≤ 128) (other : j+8 ≤ 128) (apart : d+8 ≤ j ∨ j+8 ≤ d) (w : Address) :
    wordAt (written m (slot p d) w) (slot p j) = wordAt m (slot p j) := by
  apply wordPreserved
  rw [(stackFit geo fit).2.1,(stackFit geo other).2.1]
  omega


structure Spills (p : Buffers) (s : RAMMachine) (m : Bytes) : Prop where
  saved1 : wordAt m (slot p 0) = (reg s .x1)
  saved8 : wordAt m (slot p 8) = (reg s .x8)
  saved9 : wordAt m (slot p 16) = (reg s .x9)
  saved18 : wordAt m (slot p 24) = (reg s .x18)
  saved19 : wordAt m (slot p 32) = (reg s .x19)
  saved20 : wordAt m (slot p 40) = (reg s .x20)
  saved21 : wordAt m (slot p 48) = (reg s .x21)
  saved22 : wordAt m (slot p 56) = (reg s .x22)
  saved23 : wordAt m (slot p 64) = (reg s .x23)
  saved24 : wordAt m (slot p 72) = (reg s .x24)
  saved25 : wordAt m (slot p 80) = (reg s .x25)
  saved26 : wordAt m (slot p 88) = (reg s .x26)
  saved27 : wordAt m (slot p 96) = (reg s .x27)

def save (p : Buffers) (s : RAMMachine) (m : Bytes) :=
  let m1 := written m (slot p 0) (reg s .x1)
  let m2 := written m1 (slot p 8) (reg s .x8)
  let m3 := written m2 (slot p 16) (reg s .x9)
  let m4 := written m3 (slot p 24) (reg s .x18)
  let m5 := written m4 (slot p 32) (reg s .x19)
  let m6 := written m5 (slot p 40) (reg s .x20)
  let m7 := written m6 (slot p 48) (reg s .x21)
  let m8 := written m7 (slot p 56) (reg s .x22)
  let m9 := written m8 (slot p 64) (reg s .x23)
  let m10 := written m9 (slot p 72) (reg s .x24)
  let m11 := written m10 (slot p 80) (reg s .x25)
  let m12 := written m11 (slot p 88) (reg s .x26)
  let m13 := written m12 (slot p 96) (reg s .x27)
  m13

theorem saved (g : Geometry .linuxRV p) (s : RAMMachine) (m : Bytes) :
    Spills p s (save p s m) ∧
    MemoryFrame (p.stackWrite .linuxRV).Contains m (save p s m) := by
  let m1 := written m (slot p 0) (reg s .x1)
  let m2 := written m1 (slot p 8) (reg s .x8)
  let m3 := written m2 (slot p 16) (reg s .x9)
  let m4 := written m3 (slot p 24) (reg s .x18)
  let m5 := written m4 (slot p 32) (reg s .x19)
  let m6 := written m5 (slot p 40) (reg s .x20)
  let m7 := written m6 (slot p 48) (reg s .x21)
  let m8 := written m7 (slot p 56) (reg s .x22)
  let m9 := written m8 (slot p 64) (reg s .x23)
  let m10 := written m9 (slot p 72) (reg s .x24)
  let m11 := written m10 (slot p 80) (reg s .x25)
  let m12 := written m11 (slot p 88) (reg s .x26)
  let m13 := written m12 (slot p 96) (reg s .x27)
  constructor
  · constructor
    · exact (slotKeep g m12 96 0 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 0 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 0 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 0 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 0 (by decide) (by decide) (by decide) (reg s .x23)).trans
        ((slotKeep g m7 56 0 (by decide) (by decide) (by decide) (reg s .x22)).trans
        ((slotKeep g m6 48 0 (by decide) (by decide) (by decide) (reg s .x21)).trans
        ((slotKeep g m5 40 0 (by decide) (by decide) (by decide) (reg s .x20)).trans
        ((slotKeep g m4 32 0 (by decide) (by decide) (by decide) (reg s .x19)).trans
        ((slotKeep g m3 24 0 (by decide) (by decide) (by decide) (reg s .x18)).trans
        ((slotKeep g m2 16 0 (by decide) (by decide) (by decide) (reg s .x9)).trans
        ((slotKeep g m1 8 0 (by decide) (by decide) (by decide) (reg s .x8)).trans
        (wordWritten m (slot p 0) (reg s .x1)))))))))))))
    · exact (slotKeep g m12 96 8 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 8 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 8 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 8 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 8 (by decide) (by decide) (by decide) (reg s .x23)).trans
        ((slotKeep g m7 56 8 (by decide) (by decide) (by decide) (reg s .x22)).trans
        ((slotKeep g m6 48 8 (by decide) (by decide) (by decide) (reg s .x21)).trans
        ((slotKeep g m5 40 8 (by decide) (by decide) (by decide) (reg s .x20)).trans
        ((slotKeep g m4 32 8 (by decide) (by decide) (by decide) (reg s .x19)).trans
        ((slotKeep g m3 24 8 (by decide) (by decide) (by decide) (reg s .x18)).trans
        ((slotKeep g m2 16 8 (by decide) (by decide) (by decide) (reg s .x9)).trans
        (wordWritten m1 (slot p 8) (reg s .x8))))))))))))
    · exact (slotKeep g m12 96 16 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 16 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 16 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 16 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 16 (by decide) (by decide) (by decide) (reg s .x23)).trans
        ((slotKeep g m7 56 16 (by decide) (by decide) (by decide) (reg s .x22)).trans
        ((slotKeep g m6 48 16 (by decide) (by decide) (by decide) (reg s .x21)).trans
        ((slotKeep g m5 40 16 (by decide) (by decide) (by decide) (reg s .x20)).trans
        ((slotKeep g m4 32 16 (by decide) (by decide) (by decide) (reg s .x19)).trans
        ((slotKeep g m3 24 16 (by decide) (by decide) (by decide) (reg s .x18)).trans
        (wordWritten m2 (slot p 16) (reg s .x9)))))))))))
    · exact (slotKeep g m12 96 24 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 24 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 24 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 24 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 24 (by decide) (by decide) (by decide) (reg s .x23)).trans
        ((slotKeep g m7 56 24 (by decide) (by decide) (by decide) (reg s .x22)).trans
        ((slotKeep g m6 48 24 (by decide) (by decide) (by decide) (reg s .x21)).trans
        ((slotKeep g m5 40 24 (by decide) (by decide) (by decide) (reg s .x20)).trans
        ((slotKeep g m4 32 24 (by decide) (by decide) (by decide) (reg s .x19)).trans
        (wordWritten m3 (slot p 24) (reg s .x18))))))))))
    · exact (slotKeep g m12 96 32 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 32 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 32 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 32 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 32 (by decide) (by decide) (by decide) (reg s .x23)).trans
        ((slotKeep g m7 56 32 (by decide) (by decide) (by decide) (reg s .x22)).trans
        ((slotKeep g m6 48 32 (by decide) (by decide) (by decide) (reg s .x21)).trans
        ((slotKeep g m5 40 32 (by decide) (by decide) (by decide) (reg s .x20)).trans
        (wordWritten m4 (slot p 32) (reg s .x19)))))))))
    · exact (slotKeep g m12 96 40 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 40 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 40 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 40 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 40 (by decide) (by decide) (by decide) (reg s .x23)).trans
        ((slotKeep g m7 56 40 (by decide) (by decide) (by decide) (reg s .x22)).trans
        ((slotKeep g m6 48 40 (by decide) (by decide) (by decide) (reg s .x21)).trans
        (wordWritten m5 (slot p 40) (reg s .x20))))))))
    · exact (slotKeep g m12 96 48 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 48 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 48 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 48 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 48 (by decide) (by decide) (by decide) (reg s .x23)).trans
        ((slotKeep g m7 56 48 (by decide) (by decide) (by decide) (reg s .x22)).trans
        (wordWritten m6 (slot p 48) (reg s .x21)))))))
    · exact (slotKeep g m12 96 56 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 56 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 56 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 56 (by decide) (by decide) (by decide) (reg s .x24)).trans
        ((slotKeep g m8 64 56 (by decide) (by decide) (by decide) (reg s .x23)).trans
        (wordWritten m7 (slot p 56) (reg s .x22))))))
    · exact (slotKeep g m12 96 64 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 64 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 64 (by decide) (by decide) (by decide) (reg s .x25)).trans
        ((slotKeep g m9 72 64 (by decide) (by decide) (by decide) (reg s .x24)).trans
        (wordWritten m8 (slot p 64) (reg s .x23)))))
    · exact (slotKeep g m12 96 72 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 72 (by decide) (by decide) (by decide) (reg s .x26)).trans
        ((slotKeep g m10 80 72 (by decide) (by decide) (by decide) (reg s .x25)).trans
        (wordWritten m9 (slot p 72) (reg s .x24))))
    · exact (slotKeep g m12 96 80 (by decide) (by decide) (by decide) (reg s .x27)).trans
        ((slotKeep g m11 88 80 (by decide) (by decide) (by decide) (reg s .x26)).trans
        (wordWritten m10 (slot p 80) (reg s .x25)))
    · exact (slotKeep g m12 96 88 (by decide) (by decide) (by decide) (reg s .x27)).trans
        (wordWritten m11 (slot p 88) (reg s .x26))
    · exact wordWritten m12 (slot p 96) (reg s .x27)
  · exact (MemoryFrame.store m (slot p 0) (reg s .x1) (stackFit g (d := 0) (by decide)).1).trans
      ((MemoryFrame.store m1 (slot p 8) (reg s .x8) (stackFit g (d := 8) (by decide)).1).trans
      ((MemoryFrame.store m2 (slot p 16) (reg s .x9) (stackFit g (d := 16) (by decide)).1).trans
      ((MemoryFrame.store m3 (slot p 24) (reg s .x18) (stackFit g (d := 24) (by decide)).1).trans
      ((MemoryFrame.store m4 (slot p 32) (reg s .x19) (stackFit g (d := 32) (by decide)).1).trans
      ((MemoryFrame.store m5 (slot p 40) (reg s .x20) (stackFit g (d := 40) (by decide)).1).trans
      ((MemoryFrame.store m6 (slot p 48) (reg s .x21) (stackFit g (d := 48) (by decide)).1).trans
      ((MemoryFrame.store m7 (slot p 56) (reg s .x22) (stackFit g (d := 56) (by decide)).1).trans
      ((MemoryFrame.store m8 (slot p 64) (reg s .x23) (stackFit g (d := 64) (by decide)).1).trans
      ((MemoryFrame.store m9 (slot p 72) (reg s .x24) (stackFit g (d := 72) (by decide)).1).trans
      ((MemoryFrame.store m10 (slot p 80) (reg s .x25) (stackFit g (d := 80) (by decide)).1).trans
      ((MemoryFrame.store m11 (slot p 88) (reg s .x26) (stackFit g (d := 88) (by decide)).1).trans
      (MemoryFrame.store m12 (slot p 96) (reg s .x27) (stackFit g (d := 96) (by decide)).1))))))))))))

end Quic.DiscardSpace.Machine.RISCV64
