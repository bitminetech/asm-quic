import Proofs.QuicTPReadRISCV64Range

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def capLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨address b.entry (readOffset k + 4),fetchWidth (address b.entry (readOffset k + 4)) (readOffset k + 4),[(.write,arg .linuxRV b 32,8)]⟩,
   ⟨address b.entry (readOffset k + 6),fetchWidth (address b.entry (readOffset k + 6)) (readOffset k + 6),[]⟩,
   ⟨address b.entry (readOffset k + 10),fetchWidth (address b.entry (readOffset k + 10)) (readOffset k + 10),[]⟩,
   ⟨address b.entry (readOffset k + 12),fetchWidth (address b.entry (readOffset k + 12)) (readOffset k + 12),[]⟩]

theorem capScope (k : ReadKind) (e : Loaded l a) :
    Scoped .linuxRV a.b (capLog k a.b) := by
  have g := e.geometry
  have top : readOffset k ≤ 316 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (readOffset k + 4))
    (by change readOffset k + 4 + _ ≤ 1088;have := (fw (readOffset k + 4)).2;omega) (fw (readOffset k + 4)).1 (singleAccess
      (x := (.write,arg .linuxRV a.b 32,8))
      (show writes .linuxRV a.b (arg .linuxRV a.b 32) 8 from g.argWrite (by decide)))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 6))
    (by change readOffset k + 6 + _ ≤ 1088;have := (fw (readOffset k + 6)).2;omega) (fw (readOffset k + 6)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 10))
    (by change readOffset k + 10 + _ ≤ 1088;have := (fw (readOffset k + 10)).2;omega) (fw (readOffset k + 10)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 12))
    (by change readOffset k + 12 + _ ≤ 1088;have := (fw (readOffset k + 12)).2;omega) (fw (readOffset k + 12)).1 noAccess) ?_
  exact Scoped.empty

def moveLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨address b.entry (readOffset k + 16),fetchWidth (address b.entry (readOffset k + 16)) (readOffset k + 16),[]⟩]

theorem moveScope (k : ReadKind) (e : Loaded l a) :
    Scoped .linuxRV a.b (moveLog k a.b) := by
  have g := e.geometry
  have top : readOffset k ≤ 316 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (readOffset k + 16))
    (by change readOffset k + 16 + _ ≤ 1088;have := (fw (readOffset k + 16)).2;omega) (fw (readOffset k + 16)).1 noAccess) ?_
  exact Scoped.empty

def saveLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨address b.entry (readOffset k + 18),fetchWidth (address b.entry (readOffset k + 18)) (readOffset k + 18),[(.write,arg .linuxRV b 8,8)]⟩,
   ⟨address b.entry (readOffset k + 20),fetchWidth (address b.entry (readOffset k + 20)) (readOffset k + 20),[]⟩,
   ⟨address b.entry (readOffset k + 22),fetchWidth (address b.entry (readOffset k + 22)) (readOffset k + 22),[]⟩]

theorem saveScope (k : ReadKind) (e : Loaded l a) :
    Scoped .linuxRV a.b (saveLog k a.b) := by
  have g := e.geometry
  have top : readOffset k ≤ 316 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (readOffset k + 18))
    (by change readOffset k + 18 + _ ≤ 1088;have := (fw (readOffset k + 18)).2;omega) (fw (readOffset k + 18)).1 (singleAccess
      (x := (.write,arg .linuxRV a.b 8,8))
      (show writes .linuxRV a.b (arg .linuxRV a.b 8) 8 from g.argWrite (by decide)))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 20))
    (by change readOffset k + 20 + _ ≤ 1088;have := (fw (readOffset k + 20)).2;omega) (fw (readOffset k + 20)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 22))
    (by change readOffset k + 22 + _ ≤ 1088;have := (fw (readOffset k + 22)).2;omega) (fw (readOffset k + 22)).1 noAccess) ?_
  exact Scoped.empty

def SetupKept (s t : RAMMachine) := ∀ j ∉ [Register.PC,.nextPC,.x13,.x14,.x15], t.regs.get? j = s.regs.get? j

theorem SetupKept.move {pos dst : Nat} {d b : Address} (h : SetupKept s t)
    (yes : xreg dst ∈ [Register.x13,.x14,.x15]) : SetupKept s (regStep b pos t dst d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  have ne : j ≠ xreg dst := by rintro rfl;exact hj (by simp [yes])
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ nx]
  exact h j hj

theorem SetupKept.skip {pos : Nat} {b : Address} (h : SetupKept s t) : SetupKept s (skipStep b pos t) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold skipStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx]
  exact h j hj

theorem SetupKept.jump {pos : Nat} {d b : Address} (h : SetupKept s t) : SetupKept s (jumpStep b pos t d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold jumpStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx,read_put_other _ _ _ _ nx]
  exact h j hj

theorem SetupKept.store {pos n : Nat} {ptr b : Address} {d : BitVec (8*n)}
    (h : SetupKept s t) : SetupKept s (storeStep b pos t ptr n d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (by simp)
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (by simp)
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx]
  exact h j hj

end Quic.TPRead.RISCV64
