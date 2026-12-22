import Proofs.QuicOnFinRISCV64Recover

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


theorem storedByte (t : RAMMachine) (p : Placement) (next a : Address) (d : BitVec 8) :
    (view p (store p t next a 1 d)).byteAt a = d := by
  change ((patchRAM (stage t next) (p.physical a + 0) ((d >>> 0).setWidth 8)).mem[
    (p.physical a).toNat]?).getD 0 = d
  simp [patchRAM_at]


structure Staged (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop extends Held p base s t where
  copied : ∀ j < i, (view p t).byteAt (offset (slot s 18) j) = (view p s).byteAt (offset (wire s) j)

theorem grantByte (p : Placement) (s : RAMMachine) (hi : i < 32) :
    writeAt p s (offset (slot s 18) i) 1 :=
  .inl ⟨.inl rfl,144 + i,by omega,offsetPlus (stack s) 144 i,Nat.mod_one _⟩

theorem byteIn (e : Entry p base s perm) (hi : i < 32) :
    within (bottom s) 2112 (offset (slot s 18) i) := by
  apply narrow e
  rw [slot,offsetPlus]
  exact (floor e).absolute (by omega)

theorem Staged.putByte (h : Staged p base s t i) (e : Entry p base s perm) (hi : i < 32)
    {d : BitVec 8} (eq : d = (view p s).byteAt (offset (wire s) i)) :
    Staged p base s (store p t next (offset (slot s 18) i) 1 d) (i+1) := by
  have unchanged (a : Address) (ne : a ≠ offset (slot s 18) i) :
      (view p (store p t next (offset (slot s 18) i) 1 d)).byteAt a = (view p t).byteAt a := by
    apply outside e (grantByte p s hi)
    intro j hj
    have : j = 0 := by omega
    simpa [this,offset] using ne
  have early (j l : Nat) (le : 8*j+l < 144) : offset (slot s j) l ≠ offset (slot s 18) i := by
    rw [slot,slot,offsetPlus,offsetPlus]
    intro hit
    have := offsetInj (by omega) (by omega) hit
    omega
  refine ⟨⟨h.sp.stored,?_,?_,?_⟩,?_⟩
  · intro j hj
    refine Eq.trans ?_ (h.slots j hj)
    apply mapped_agrees
    exact fun k hk => unchanged _ (early j k (by omega))
  · intro a ha
    exact (unchanged a (fun he => ha (he.symm ▸ byteIn e hi))).trans (h.data a ha)
  · exact (collect_eq (fun j hj => unchanged _ (early 14 j (by omega)))).trans h.mac
  · intro j hj
    by_cases hit : j = i
    · subst j
      rw [storedByte]
      exact eq
    exact (unchanged _ (fun w => hit (offsetInj (by omega) (by omega) w))).trans (h.copied j (by omega))

theorem stagedSet (_pos : At p base s (set t next k v) off) (h : Staged p base s t i)
    (ok : xreg 2 ≠ xreg k) : Staged p base s (set t next k v) i :=
  ⟨⟨h.sp.keep ok,h.slots,h.data,h.mac⟩,h.copied⟩

structure Loop (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (if i < 32 then 94 else 112)
  saved : Staged p base s t i
  src : HasWord t 10 (offset (wire s) i)
  output : HasWord t 11 (slot s 14)
  dst : HasWord t 5 (offset (slot s 18) i)
  remaining : HasWord t 6 (BitVec.ofNat 64 (32 - i))

def setupLog (base : Address) := [quiet base 82,quiet base 84,quiet base 86,quiet base 90]

theorem setup (e : Entry p base s perm) (pos : At p base s t 82) (h : Held p base s t)
    (arg : HasWord t 19 (wire s)) :
    ∃ u, Path base t (setupLog base) u ∧ Loop p base s u 0 := by
  obtain ⟨p82,b⟩ := pos.addReg e (zero _) arg (.inl rfl) (.inr (valid 19 (by decide)))
    10 (valid 10 (by decide)) site82
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p82 b
  have hb := stagedSet b (i:=0) ⟨h,by intro j hj;omega⟩ (by decide)
  obtain ⟨p84,c⟩ := b.addi e hb.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 112 site84
  have hc := stagedSet c hb (by decide)
  obtain ⟨p86,d⟩ := c.addi e hc.sp (.inr (valid 2 (by decide))) 5 (valid 5 (by decide)) 144 site86
  have hd := stagedSet d hc (by decide)
  obtain ⟨p90,f⟩ := d.addi e (zero _) (.inl rfl) 6 (valid 6 (by decide)) 32 site90
  refine ⟨_,p82.trans (p84.trans (p86.trans p90)),f,stagedSet f hd (by decide),?_,
    carried f (carried d (written c (by decide)) (by decide)) (by decide),?_,written f (by decide)⟩
  · simp only [offset,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    exact carried f (carried d (carried c (written b (by decide)) (by decide)) (by decide)) (by decide)
  · simp only [offset,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    exact carried f (written d (by decide)) (by decide)

end Quic.OnFin.RISCV64
