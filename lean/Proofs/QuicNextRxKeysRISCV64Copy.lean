import Proofs.QuicNextRxKeysRISCV64Ready
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



open Quic.ExpandLabel (collect_eq collect_split)
theorem nested (a : Address) (i j : Nat) : offset (offset a i) j = offset a (i+j) :=
  addOffset _ _ _

theorem wordEq {m n : LinuxMapping} (h : mappedBytes m a 8 = mappedBytes n b 8) :
    Quic.ExpandLabel.collect m.byteAt a 8 = Quic.ExpandLabel.collect n.byteAt b 8 := by
  apply collect_eq
  intro i hi
  exact (mapped_octet m a _ hi).symm.trans
    ((congrArg (fun v : Address => v.extractLsb' (8 * i) 8) h).trans (mapped_octet n b _ hi))

def copied (p : Placement) (base : Address) (t : RAMMachine) (a b : Address) :=
  store p (store p t (offset base 100) b 8 (mappedBytes (view p t) a 8)) (offset base 104)
    (offset b 8) 8 (mappedBytes (view p t) (offset a 8) 8)

theorem pairCopy (e : Entry p base s perm) (t : RAMMachine) (a b : Address)
    (g : writeAt s b 8) (k : writeAt s (offset b 8) 8) :
    Quic.ExpandLabel.collect (view p (copied p base t a b)).byteAt b 16 = Quic.ExpandLabel.collect (view p t).byteAt a 16 := by
  rw [collect_split _ b 8 8,collect_split _ a 8 8]
  have join {x y z w : List UInt8} (h : x = y) (k : z = w) : x ++ z = y ++ w := by rw [h,k]
  apply join
  · apply wordEq
    refine Eq.trans ?_ (storedWord (t:=t) (next:=offset base 100) e g (mappedBytes (view p t) a 8))
    apply mapped_agrees
    intro i hi
    apply outside e k
    intro j hj eq
    rw [nested] at eq
    have := offsetInj (by omega) (by omega) eq
    omega
  · exact wordEq (storedWord (next:=offset base 104)
      (t:=store p t (offset base 100) b 8 (mappedBytes (view p t) a 8)) e k
      (mappedBytes (view p t) (offset a 8) 8))

theorem pairKeep (e : Entry p base s perm) (t : RAMMachine) (a b : Address)
    (g : writeAt s b 8) (k : writeAt s (offset b 8) 8)
    (x : Address) (away : ∀ i < 16, x ≠ offset b i) :
    (view p (copied p base t a b)).byteAt x = (view p t).byteAt x := by
  unfold copied
  rw [outside e k _ (by intro i hi;rw [nested];exact away _ (by omega))]
  exact outside e g _ (fun i hi => away _ (by omega))

def target (s : RAMMachine) := offset (dstAt s) 32

theorem grant0 (s : RAMMachine) : writeAt s (target s) 8 := .inr ⟨rfl,0,by decide,rfl⟩

theorem grant1 (s : RAMMachine) : writeAt s (offset (target s) 8) 8 := by
  rw [target,nested]
  exact .inr ⟨rfl,1,by decide,rfl⟩

theorem committed (e : Entry p base s perm) (slots : Slots p s t 13)
    (progress : Derived (bottom s) 1824 (pointers base s) (view p s).byteAt (view p t).byteAt) :
    let u := copied p base t (hpAt s) (target s)
    Slots p s u 13 ∧ Post (bottom s) 1824 (pointers base s) (view p s).byteAt (view p u).byteAt := by
  have keep := pairKeep e t (hpAt s) (target s) (grant0 s) (grant1 s)
  constructor
  · intro i hi
    refine Eq.trans ?_ (slots i hi)
    apply mapped_agrees
    intro j hj
    apply keep
    intro l hl eq
    rw [slot,addOffset,target,nested] at eq
    apply e.expandSep (8 * i+j) (by omega)
    rw [eq]
    exact .inr ⟨32+l,by omega,rfl⟩
  · apply finish e.inputs progress
    · exact pairCopy e t _ _ (grant0 s) (grant1 s)
    · intro x far
      apply keep
      rintro i hi rfl
      have bound : (target s).toNat + 16 ≤ 2^64 := by
        have loc : (target s).toNat = (dst (pointers base s)).toNat + 32 :=
          Quic.DeriveKeys.pos e.inputs.output.bound (i:=32) (by decide)
        have := e.inputs.output.bound
        omega
      exact far (Quic.HkdfExtract.inside bound hi)

end Quic.NextRxKeys.RISCV64
