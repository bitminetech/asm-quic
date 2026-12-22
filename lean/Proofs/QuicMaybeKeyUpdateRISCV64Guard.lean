import Proofs.QuicMaybeKeyUpdateRISCV64Ready

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

open Quic.HeapFree.RISCV64 (Condition)

def getWord (base conn : Address) (off i : Nat) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(.read,offset conn i,8)]⟩

def log28 (base conn : Address) : List Event :=
  [getWord base conn 28 8,quiet base 32,quiet base 34]

theorem guard28 (e : Entry p base s perm) (r : Ready p base s t) (pos : At p base s t 28) :
    ∃ u, Path base t (log28 base (conn s)) u ∧ Ready p base s u ∧
      At p base s u (if (control p s).state = 2 then 38 else 116) := by
  have h : mappedBytes (view p t) (offset (conn s) 8) 8 = (control p s).state :=
    r.field e (i:=8) (by decide)
  obtain ⟨pre,b1⟩ := pos.load8 e r.owner (.inr (valid _ (by decide))) 5 (valid _ (by decide)) 8
    site28 (d:=offset (conn s) 8) rfl (.inr ⟨rfl,.inl ⟨8,by decide,rfl⟩⟩)
    (fieldAlign e (by decide) (by decide))
  rw [h] at pre b1
  have event : observe (offset base 28) 28 t = getWord base (conn s) 28 8 := by
    rw [← reg9 r.owner];rfl
  rw [event] at pre
  have r1 := r.setReg (by decide) (by decide) (by decide) b1
  have val := written b1 (by decide)
  obtain ⟨mid,b2⟩ := b1.addi e (zero _) (.inl rfl) 6 (valid _ (by decide)) (2) site32
  have r2 := r1.setReg (by decide) (by decide) (by decide) b2
  have lhs := carried b2 val (by decide)
  have rhs : HasWord (set _ _ 6 _) 6 (2) := written b2 (by decide)
  obtain ⟨last,atEnd⟩ := b2.branch e lhs (.inr (valid _ (by decide)))
    rhs (.inr (valid _ (by decide))) .ne 82 site34
    (dest:=116) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have flag : (Condition.ne.holds ((control p s).state) (2) = true) ↔ ¬ ((control p s).state = 2) := by simp [Condition.holds]
  by_cases ok : (control p s).state = 2
  · rw [if_pos ok]
    have no := mt flag.mp (fun neg => neg ok)
    simp only [if_neg no] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.skip atEnd,atEnd⟩
  · rw [if_neg ok]
    simp only [if_pos (flag.mpr ok)] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.jump atEnd,atEnd⟩

def log38 (base conn : Address) : List Event :=
  [getWord base conn 38 72,quiet base 42,quiet base 46]

theorem guard38 (e : Entry p base s perm) (r : Ready p base s t) (pos : At p base s t 38) :
    ∃ u, Path base t (log38 base (conn s)) u ∧ Ready p base s u ∧
      At p base s u (if (control p s).flags &&& 8 ≠ 0 then 50 else 116) := by
  have h : mappedBytes (view p t) (offset (conn s) 72) 8 = (control p s).flags :=
    r.field e (i:=72) (by decide)
  obtain ⟨pre,b1⟩ := pos.load8 e r.owner (.inr (valid _ (by decide))) 5 (valid _ (by decide)) 72
    site38 (d:=offset (conn s) 72) rfl (.inr ⟨rfl,.inl ⟨72,by decide,rfl⟩⟩)
    (fieldAlign e (by decide) (by decide))
  rw [h] at pre b1
  have event : observe (offset base 38) 38 t = getWord base (conn s) 38 72 := by
    rw [← reg9 r.owner];rfl
  rw [event] at pre
  have r1 := r.setReg (by decide) (by decide) (by decide) b1
  have val := written b1 (by decide)
  obtain ⟨mid,b2⟩ := b1.andi e val (valid _ (by decide)) 8 site42
  have r2 := r1.setReg (by decide) (by decide) (by decide) b2
  have lhs : HasWord (set _ _ 5 _) 5 ((control p s).flags &&& 8) := written b2 (by decide)
  obtain ⟨last,atEnd⟩ := b2.branch e lhs (.inr (valid _ (by decide)))
    (zero _) (.inl rfl) .eq 70 site46
    (dest:=116) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have flag : (Condition.eq.holds (((control p s).flags &&& 8)) (0) = true) ↔ ¬ ((control p s).flags &&& 8 ≠ 0) := by simp [Condition.holds]
  by_cases ok : (control p s).flags &&& 8 ≠ 0
  · rw [if_pos ok]
    have no := mt flag.mp (fun neg => neg ok)
    simp only [if_neg no] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.skip atEnd,atEnd⟩
  · rw [if_neg ok]
    simp only [if_pos (flag.mpr ok)] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.jump atEnd,atEnd⟩

def log50 (base conn : Address) : List Event :=
  [getWord base conn 50 2008,quiet base 54,quiet base 56]

theorem guard50 (e : Entry p base s perm) (r : Ready p base s t) (pos : At p base s t 50) :
    ∃ u, Path base t (log50 base (conn s)) u ∧ Ready p base s u ∧
      At p base s u (if (control p s).previousUntil = -1 then 60 else 116) := by
  have h : mappedBytes (view p t) (offset (conn s) 2008) 8 = (control p s).previousUntil :=
    r.field e (i:=2008) (by decide)
  obtain ⟨pre,b1⟩ := pos.load8 e r.owner (.inr (valid _ (by decide))) 5 (valid _ (by decide)) 2008
    site50 (d:=offset (conn s) 2008) rfl (.inr ⟨rfl,.inl ⟨2008,by decide,rfl⟩⟩)
    (fieldAlign e (by decide) (by decide))
  rw [h] at pre b1
  have event : observe (offset base 50) 50 t = getWord base (conn s) 50 2008 := by
    rw [← reg9 r.owner];rfl
  rw [event] at pre
  have r1 := r.setReg (by decide) (by decide) (by decide) b1
  have val := written b1 (by decide)
  obtain ⟨mid,b2⟩ := b1.addi e (zero _) (.inl rfl) 6 (valid _ (by decide)) (-1) site54
  have r2 := r1.setReg (by decide) (by decide) (by decide) b2
  have lhs := carried b2 val (by decide)
  have rhs : HasWord (set _ _ 6 _) 6 (-1) := written b2 (by decide)
  obtain ⟨last,atEnd⟩ := b2.branch e lhs (.inr (valid _ (by decide)))
    rhs (.inr (valid _ (by decide))) .ne 60 site56
    (dest:=116) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have flag : (Condition.ne.holds ((control p s).previousUntil) (-1) = true) ↔ ¬ ((control p s).previousUntil = -1) := by simp [Condition.holds]
  by_cases ok : (control p s).previousUntil = -1
  · rw [if_pos ok]
    have no := mt flag.mp (fun neg => neg ok)
    simp only [if_neg no] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.skip atEnd,atEnd⟩
  · rw [if_neg ok]
    simp only [if_pos (flag.mpr ok)] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.jump atEnd,atEnd⟩

def log76 (base conn : Address) : List Event :=
  [getWord base conn 76 2016,quiet base 80]

theorem guard76 (e : Entry p base s perm) (r : Ready p base s t) (pos : At p base s t 76)
    (arg : HasWord t 6 (threshold (control p s).configured)) :
    ∃ u, Path base t (log76 base (conn s)) u ∧ Ready p base s u ∧
      At p base s u (if (threshold (control p s).configured).toNat ≤ (control p s).sent.toNat then 84 else 116) := by
  have h : mappedBytes (view p t) (offset (conn s) 2016) 8 = (control p s).sent :=
    r.field e (i:=2016) (by decide)
  obtain ⟨pre,b1⟩ := pos.load8 e r.owner (.inr (valid _ (by decide))) 5 (valid _ (by decide)) 2016
    site76 (d:=offset (conn s) 2016) rfl (.inr ⟨rfl,.inl ⟨2016,by decide,rfl⟩⟩)
    (fieldAlign e (by decide) (by decide))
  rw [h] at pre b1
  have event : observe (offset base 76) 76 t = getWord base (conn s) 76 2016 := by
    rw [← reg9 r.owner];rfl
  rw [event] at pre
  have r1 := r.setReg (by decide) (by decide) (by decide) b1
  have val := written b1 (by decide)
  have other := carried b1 arg (by decide)
  obtain ⟨last,atEnd⟩ := b1.bltu e val (.inr (valid _ (by decide)))
    other (.inr (valid _ (by decide))) 36 site80
    (dest:=116) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have flag : (decide (((control p s).sent).toNat < (threshold (control p s).configured).toNat) = true) ↔ ¬ ((threshold (control p s).configured).toNat ≤ (control p s).sent.toNat) := by simp [Condition.holds]
  by_cases ok : (threshold (control p s).configured).toNat ≤ (control p s).sent.toNat
  · rw [if_pos ok]
    have no := mt flag.mp (fun neg => neg ok)
    simp only [if_neg no] at last atEnd
    exact ⟨_,pre.trans last,r1.skip atEnd,atEnd⟩
  · rw [if_neg ok]
    simp only [if_pos (flag.mpr ok)] at last atEnd
    exact ⟨_,pre.trans last,r1.jump atEnd,atEnd⟩

def log84 (base conn : Address) : List Event :=
  [getWord base conn 84 1352,quiet base 88,quiet base 90]

theorem guard84 (e : Entry p base s perm) (r : Ready p base s t) (pos : At p base s t 84) :
    ∃ u, Path base t (log84 base (conn s)) u ∧ Ready p base s u ∧
      At p base s u (if (control p s).largest ≠ -1 then 94 else 116) ∧ HasWord u 5 (control p s).largest := by
  have h : mappedBytes (view p t) (offset (conn s) 1352) 8 = (control p s).largest :=
    r.field e (i:=1352) (by decide)
  obtain ⟨pre,b1⟩ := pos.load8 e r.owner (.inr (valid _ (by decide))) 5 (valid _ (by decide)) 1352
    site84 (d:=offset (conn s) 1352) rfl (.inr ⟨rfl,.inl ⟨1352,by decide,rfl⟩⟩)
    (fieldAlign e (by decide) (by decide))
  rw [h] at pre b1
  have event : observe (offset base 84) 84 t = getWord base (conn s) 84 1352 := by
    rw [← reg9 r.owner];rfl
  rw [event] at pre
  have r1 := r.setReg (by decide) (by decide) (by decide) b1
  have val := written b1 (by decide)
  obtain ⟨mid,b2⟩ := b1.addi e (zero _) (.inl rfl) 6 (valid _ (by decide)) (-1) site88
  have r2 := r1.setReg (by decide) (by decide) (by decide) b2
  have lhs := carried b2 val (by decide)
  have rhs : HasWord (set _ _ 6 _) 6 (-1) := written b2 (by decide)
  obtain ⟨last,atEnd⟩ := b2.branch e lhs (.inr (valid _ (by decide)))
    rhs (.inr (valid _ (by decide))) .eq 26 site90
    (dest:=116) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have flag : (Condition.eq.holds ((control p s).largest) (-1) = true) ↔ ¬ ((control p s).largest ≠ -1) := by simp [Condition.holds]
  by_cases ok : (control p s).largest ≠ -1
  · rw [if_pos ok]
    have no := mt flag.mp (fun neg => neg ok)
    simp only [if_neg no] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.skip atEnd,atEnd,lhs.skip⟩
  · rw [if_neg ok]
    simp only [if_pos (flag.mpr ok)] at last atEnd
    exact ⟨_,pre.trans (mid.trans last),r2.jump atEnd,atEnd,lhs.jump⟩

def log94 (base conn : Address) : List Event :=
  [getWord base conn 94 2024,quiet base 98]

theorem guard94 (e : Entry p base s perm) (r : Ready p base s t) (pos : At p base s t 94)
    (arg : HasWord t 5 ((control p s).largest)) :
    ∃ u, Path base t (log94 base (conn s)) u ∧ Ready p base s u ∧
      At p base s u (if (control p s).first.toNat ≤ (control p s).largest.toNat then 102 else 116) := by
  have h : mappedBytes (view p t) (offset (conn s) 2024) 8 = (control p s).first :=
    r.field e (i:=2024) (by decide)
  obtain ⟨pre,b1⟩ := pos.load8 e r.owner (.inr (valid _ (by decide))) 6 (valid _ (by decide)) 2024
    site94 (d:=offset (conn s) 2024) rfl (.inr ⟨rfl,.inl ⟨2024,by decide,rfl⟩⟩)
    (fieldAlign e (by decide) (by decide))
  rw [h] at pre b1
  have event : observe (offset base 94) 94 t = getWord base (conn s) 94 2024 := by
    rw [← reg9 r.owner];rfl
  rw [event] at pre
  have r1 := r.setReg (by decide) (by decide) (by decide) b1
  have val := written b1 (by decide)
  have other := carried b1 arg (by decide)
  obtain ⟨last,atEnd⟩ := b1.bltu e other (.inr (valid _ (by decide)))
    val (.inr (valid _ (by decide))) 18 site98
    (dest:=116) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  have flag : (decide (((control p s).largest).toNat < ((control p s).first).toNat) = true) ↔ ¬ ((control p s).first.toNat ≤ (control p s).largest.toNat) := by simp [Condition.holds]
  by_cases ok : (control p s).first.toNat ≤ (control p s).largest.toNat
  · rw [if_pos ok]
    have no := mt flag.mp (fun neg => neg ok)
    simp only [if_neg no] at last atEnd
    exact ⟨_,pre.trans last,r1.skip atEnd,atEnd⟩
  · rw [if_neg ok]
    simp only [if_pos (flag.mpr ok)] at last atEnd
    exact ⟨_,pre.trans last,r1.jump atEnd,atEnd⟩

end Quic.MaybeKeyUpdate.RISCV64
