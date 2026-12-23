import Proofs.QuicHpCoreRISCV64Local
noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


def Recorded (p : Placement) (s t : RAMMachine) (words : List (Nat × Address)) :=
  ∀ j v, (j,v) ∈ words → rd p t (slot s j) = v

structure Staging (p : Placement) (base : Address) (s t : RAMMachine) (pc : Nat)
    (words : List (Nat × Address)) : Prop where
  atPC : At p base s t pc
  memory : Local p s t
  sp : HasWord t 2 (stack s)
  keyPtr : HasWord t 10 (key s)
  maskPtr : HasWord t 18 (mask s)
  saved : Recorded p s t words

variable {words : List (Nat × Address)}

theorem Staging.update (f : Staging p base s t pc words)
    (pos : At p base s (set t next k v) pc2)
    (sp : xreg 2 ≠ xreg k) (keyPtr : xreg 10 ≠ xreg k) (maskPtr : xreg 18 ≠ xreg k) :
    Staging p base s (set t next k v) pc2 words :=
  ⟨pos, f.memory.setReg pos, f.sp.keep sp, f.keyPtr.keep keyPtr, f.maskPtr.keep maskPtr, f.saved⟩

theorem Staging.push (f : Staging p base s t pc words) (e : Entry p base s perm)
    (pos : At p base s (store p t next (slot s i) 8 v) pc2)
    (lo : 13 ≤ i) (hi : i < 26) (fresh : ∀ j ∈ words.map Prod.fst, j < 26 ∧ i ≠ j) :
    Staging p base s (store p t next (slot s i) 8 v) pc2 ((i,v)::words) := by
  refine ⟨pos, f.memory.write e pos lo hi, f.sp.stored, f.keyPtr.stored, f.maskPtr.stored, ?_⟩
  intro j x mem
  rcases List.mem_cons.mp mem with eq | rest
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact storedWord e (slotGrant e hi) _
  · obtain ⟨hj, diff⟩ := fresh j (List.mem_map.mpr ⟨(j,x),rest,rfl⟩)
    exact (slotOther e hi hj diff).trans (f.saved j x rest)

theorem Staging.storeWord (f : Staging p base s t pc words) (e : Entry p base s perm)
    (val : HasWord t k v) (kr : ReadableReg k)
    (site : Certified pc n (.STORE (BitVec.ofNat 12 (8 * i),rx k,rx 2,8)))
    (lo : 13 ≤ i) (hi : i < 26) (fresh : ∀ j ∈ words.map Prod.fst, j < 26 ∧ i ≠ j) :
    let u := store p t (offset base (pc+n)) (slot s i) 8 v
    Path base t [observe (offset base pc) pc t] u ∧
      Staging p base s u (pc+n) ((i,v)::words) := by
  have imm : stack s + sign_extend (m:=64) (BitVec.ofNat 12 (8 * i)) = slot s i := by
    have pick : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
      i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
    rcases pick with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨path,pos⟩ := f.atPC.store8 e f.sp val (.inr (valid 2 (by decide))) kr _
    site imm (slotGrant e hi) (slotAligned e hi)
  exact ⟨path,f.push e pos lo hi fresh⟩

end Quic.HpCore.RISCV64
