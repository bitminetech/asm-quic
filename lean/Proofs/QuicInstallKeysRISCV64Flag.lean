import Proofs.QuicInstallKeysRISCV64Restore
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


theorem reg19 {a : Address} (h : HasWord t 19 a) : reg t .x19 = a := by
  change t.regs.get? .x19 = some a at h
  simp [reg,h]

def flagLog (base a : Address) : List Event :=
  [⟨offset base 78,fetchWidth (offset base 78) 78,[(.read,a,8)]⟩,quiet base 82,⟨offset base 86,fetchWidth (offset base 86) 86,[(.write,a,8)]⟩]

theorem flagPath (e : Entry p base s perm)
    (h : Returned p base s t .tx (reference (input (pointers base s) (view p s).byteAt)).keys) :
    ∃ u, Path base t (flagLog base (flagsAt s)) u ∧ Written p base s u := by
  have ok : writeAt s (flagsAt s) 8 := .inr ⟨rfl,rfl⟩
  have addr : flagsAt s + sign_extend (m:=64) (0 : BitVec 12) = flagsAt s := BitVec.add_zero _
  have loc : At p base s t 78 := h.pos
  obtain ⟨p1,a1⟩ := loc.load8 e h.space (.inr (valid 19 (by decide))) 5 (valid 5 (by decide))
    0 site78 addr (.inl ok) e.flagsAlign
  let val := mappedBytes (view p t) (flagsAt s) 8
  let t1 := set t (offset base 82) 5 val
  obtain ⟨p2,a2⟩ := a1.ori e (written a1 (by decide)) (valid 5 (by decide)) 3 site82
  let t2 := set t1 (offset base 86) 5 (val ||| 3)
  have ptr : HasWord t2 19 (flagsAt s) := (h.space.keep (by decide)).keep (by decide)
  obtain ⟨p3,a3⟩ := a2.store8 e ptr (written a2 (by decide))
    (.inr (valid 19 (by decide))) (.inr (valid 5 (by decide))) 0 site86 addr ok e.flagsAlign
  let u := store p t2 (offset base 90) (flagsAt s) 8 (val ||| 3)
  have events : [observe (offset base 78) 78 t] ++
      ([observe (offset base 82) 82 t1] ++ [observe (offset base 86) 86 t2]) =
      flagLog base (flagsAt s) := by
    have same := (reg19 ptr).trans (reg19 h.space).symm
    simp only [observe,flagLog,same,reg19 h.space,BitVec.add_zero]
    <;> rfl
  refine ⟨u,?_,a3,((h.sp.keep (by decide)).keep (by decide)).stored,?_,?_,?_⟩
  · rw [← events]
    exact p1.trans (p2.trans p3)
  · intro i hi
    refine Eq.trans ?_ (h.slots i hi)
    apply mapped_agrees
    intro j hj
    apply outside e ok
    intro l hl eq
    rw [slot,addOffset] at eq
    apply e.expandSep (8 * i+j) (by omega)
    rw [eq]
    exact .inr (.inr ⟨l,hl,rfl⟩)
  · have ret := h.result
    change HasWord t 10 (flagsAt s + 320 + 48) at ret
    rw [BitVec.add_assoc] at ret
    exact ((ret.keep (by decide)).keep (by decide)).stored
  · apply finish e.inputs h.progress
    · rw [← wordRead,← wordRead]
      exact storedWord e ok _
    · intro x far
      apply outside e ok
      rintro i hi rfl
      have bound : (flagsAt s).toNat + 8 ≤ 2^64 := by
        have full : (flagsAt s).toNat + 496 ≤ 2^64 := e.inputs.space.bound
        omega
      exact far (Quic.HkdfExtract.inside bound hi)

end Quic.InstallKeys.RISCV64
