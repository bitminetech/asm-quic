import Proofs.QuicUnprotectRISCV64Store

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}





open Quic.InstallKeys.RISCV64 (wordRead)

theorem windowGrant (fit : (pointers s).fits) (hi : i < 4) :
    writeAt p s (atByte (pointers s).window i) 1 := by
  rw [Args.windowAt,plus]
  unfold Args.fits at fit
  exact .inr (.inl ⟨.inl rfl,(pointers s).pn.toNat + i,
    show (pointers s).pn.toNat + i+1 ≤ (pointers s).total.toNat by omega,rfl,Nat.mod_one _⟩)

theorem offByte (e : Entry p base s perm) (ok : writeAt p s a 1) (d : BitVec 8)
    (b : Address) (ne : b ≠ a) :
    (view p (store p t next a 1 d)).byteAt b = (view p t).byteAt b := by
  apply outside e ok
  intro i hi
  have eq : i = 0 := by omega
  subst i;simpa [offset] using ne

def window0 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 240 false (atByte (pointers s).window 0) 1,
   touch base 244 true (atByte (pointers s).hp.sample 1) 1]

theorem fill0 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Filling p base s t 240 0) :
    ∃ u, Path base t (window0 base s) u ∧ Filling p base s u 248 1 := by
  let a := atByte (pointers s).window 0
  let b := atByte (pointers s).hp.sample (1+0)
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.window (.inr (valid 6 (by decide))) 5 (valid 5 (by decide))
    0 site240 (d:=a) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 240) 240 t = touch base 240 false a 1 := by
    simp only [observe,reg6 h.window];simp [touch,a,atByte]
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 244) 5 (x.setWidth 64)
  let z := store p y (offset base 248) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 10 (pointers s).hp.sample := carried pos h.dst (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 10 (by decide))) (.inr (valid 5 (by decide))) 1 site244
    (d:=b) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 244) 244 y = touch base 244 true b 1 := by
    simp only [observe,reg10 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 248) e (sampleGrant (i:=1+0) (by decide)) _
  have slots := Sampled.slotsKept (u:=z) e h.slots fun c off => same c fun eq =>
    off (eq.symm ▸ (show within (pointers s).hp.sample 16 b from inside e.buffers.dst.bound (by decide)))
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.off (by decide)).stored,
    (carried pos h.scratch (by decide)).stored,
    (carried pos h.dst (by decide)).stored,
    (carried pos h.count (by decide)).stored,
    (carried pos h.mask (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def window1 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 248 false (atByte (pointers s).window 1) 1,
   touch base 252 true (atByte (pointers s).hp.sample 2) 1]

theorem fill1 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Filling p base s t 248 1) :
    ∃ u, Path base t (window1 base s) u ∧ Filling p base s u 256 2 := by
  let a := atByte (pointers s).window 1
  let b := atByte (pointers s).hp.sample (1+1)
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.window (.inr (valid 6 (by decide))) 5 (valid 5 (by decide))
    1 site248 (d:=a) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 248) 248 t = touch base 248 false a 1 := by
    simp only [observe,reg6 h.window];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 252) 5 (x.setWidth 64)
  let z := store p y (offset base 256) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 10 (pointers s).hp.sample := carried pos h.dst (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 10 (by decide))) (.inr (valid 5 (by decide))) 2 site252
    (d:=b) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 252) 252 y = touch base 252 true b 1 := by
    simp only [observe,reg10 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 256) e (sampleGrant (i:=1+1) (by decide)) _
  have slots := Sampled.slotsKept (u:=z) e h.slots fun c off => same c fun eq =>
    off (eq.symm ▸ (show within (pointers s).hp.sample 16 b from inside e.buffers.dst.bound (by decide)))
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.off (by decide)).stored,
    (carried pos h.scratch (by decide)).stored,
    (carried pos h.dst (by decide)).stored,
    (carried pos h.count (by decide)).stored,
    (carried pos h.mask (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def window2 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 256 false (atByte (pointers s).window 2) 1,
   touch base 260 true (atByte (pointers s).hp.sample 3) 1]

theorem fill2 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Filling p base s t 256 2) :
    ∃ u, Path base t (window2 base s) u ∧ Filling p base s u 264 3 := by
  let a := atByte (pointers s).window 2
  let b := atByte (pointers s).hp.sample (1+2)
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.window (.inr (valid 6 (by decide))) 5 (valid 5 (by decide))
    2 site256 (d:=a) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 256) 256 t = touch base 256 false a 1 := by
    simp only [observe,reg6 h.window];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 260) 5 (x.setWidth 64)
  let z := store p y (offset base 264) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 10 (pointers s).hp.sample := carried pos h.dst (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 10 (by decide))) (.inr (valid 5 (by decide))) 3 site260
    (d:=b) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 260) 260 y = touch base 260 true b 1 := by
    simp only [observe,reg10 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 264) e (sampleGrant (i:=1+2) (by decide)) _
  have slots := Sampled.slotsKept (u:=z) e h.slots fun c off => same c fun eq =>
    off (eq.symm ▸ (show within (pointers s).hp.sample 16 b from inside e.buffers.dst.bound (by decide)))
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.off (by decide)).stored,
    (carried pos h.scratch (by decide)).stored,
    (carried pos h.dst (by decide)).stored,
    (carried pos h.count (by decide)).stored,
    (carried pos h.mask (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def window3 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 264 false (atByte (pointers s).window 3) 1,
   touch base 268 true (atByte (pointers s).hp.sample 4) 1]

theorem fill3 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Filling p base s t 264 3) :
    ∃ u, Path base t (window3 base s) u ∧ Filling p base s u 272 4 := by
  let a := atByte (pointers s).window 3
  let b := atByte (pointers s).hp.sample (1+3)
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.window (.inr (valid 6 (by decide))) 5 (valid 5 (by decide))
    3 site264 (d:=a) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 264) 264 t = touch base 264 false a 1 := by
    simp only [observe,reg6 h.window];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 268) 5 (x.setWidth 64)
  let z := store p y (offset base 272) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 10 (pointers s).hp.sample := carried pos h.dst (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 10 (by decide))) (.inr (valid 5 (by decide))) 4 site268
    (d:=b) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 268) 268 y = touch base 268 true b 1 := by
    simp only [observe,reg10 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 272) e (sampleGrant (i:=1+3) (by decide)) _
  have slots := Sampled.slotsKept (u:=z) e h.slots fun c off => same c fun eq =>
    off (eq.symm ▸ (show within (pointers s).hp.sample 16 b from inside e.buffers.dst.bound (by decide)))
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.off (by decide)).stored,
    (carried pos h.scratch (by decide)).stored,
    (carried pos h.dst (by decide)).stored,
    (carried pos h.count (by decide)).stored,
    (carried pos h.mask (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def windowLog (base : Address) (s : RAMMachine) : List Event :=
  window0 base s ++ window1 base s ++ window2 base s ++ window3 base s

theorem windowPath (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Filling p base s t 240 0) :
    ∃ u, Path base t (windowLog base s) u ∧ Filling p base s u 272 4 := by
  obtain ⟨_,p0,h0⟩ := fill0 e fit h
  obtain ⟨_,p1,h1⟩ := fill1 e fit h0
  obtain ⟨_,p2,h2⟩ := fill2 e fit h1
  obtain ⟨_,p3,h3⟩ := fill3 e fit h2
  exact ⟨_,((p0.trans p1).trans p2).trans p3,h3⟩

#print axioms windowPath
end Quic.Unprotect.RISCV64
