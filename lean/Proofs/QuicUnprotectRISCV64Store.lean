import Proofs.QuicUnprotectRISCV64Setup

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

theorem writeOutside (e : Entry p base s perm) (ok : writeAt p s a n)
    (room : a.toNat+n ≤ 2^64) (d : BitVec (8*n))
    (b : Address) (sep : ¬within a n b) :
    (view p (store p t next a n d)).byteAt b = (view p t).byteAt b := by
  apply outside e ok
  intro i hi eq
  subst b;exact sep (inside room hi)

theorem wordValue (e : Entry p base s perm) (ok : writeAt p s a 8) (v : Address) :
    Quic.CrxTouches.Registered.read64 (view p (store p t next a 8 v)).byteAt a = v := by
  rw [←wordRead]
  exact storedWord e ok v

theorem wordLane (e : Entry p base s perm) (ok : writeAt p s a 8) (v : Address) (i : Nat) (hi : i < 5) :
    (view p (store p t next a 8 v)).byteAt (atByte a i) = (Quic.MaskHeader.lane v i).toBitVec := by
  rw [←laneRead (view p (store p t next a 8 v)).byteAt a i hi,wordValue e ok]

theorem firstWritten (e : Entry p base s perm) (ok : writeAt p s a 8) (x : BitVec 8) :
    (view p (store p t next a 8 (x.setWidth 64))).byteAt a = x := by
  simpa [Quic.MaskHeader.lane,atByte,BitVec.setWidth_setWidth_of_le] using
    wordLane (t:=t) (next:=next) e ok (x.setWidth 64) 0 (by decide)

theorem countGrant (e : Entry p base s perm) : writeAt p s (pointers s).count 8 :=
  .inr (.inr ⟨.inr rfl,8,by decide,rfl,e.buffers.countAligned⟩)

theorem headGrant (e : Entry p base s perm) : writeAt p s (pointers s).hp.sample 8 :=
  .inr (.inr ⟨.inr rfl,0,by decide,(BitVec.add_zero _).symm,(e.buffers.child (Nat.le_refl _)).sampleAligned⟩)

structure Filling (p : Placement) (base : Address) (s t : RAMMachine) (pc k : Nat) : Prop where
  pos : At p base s t pc
  sp : HasWord t 2 (stack s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  dst : HasWord t 10 (pointers s).hp.sample
  count : HasWord t 11 (pointers s).count
  mask : HasWord t 12 (pointers s).hp.mask
  window : HasWord t 6 (pointers s).window
  slots : Slots p s t
  data : Gathering (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt k

def firstLog (base : Address) (s : RAMMachine) :=
  [touch base 224 true (pointers s).count 8,touch base 228 false (buf s) 1,
   touch base 232 true (pointers s).hp.sample 8,quiet base 236]

theorem firstPath (e : Entry p base s perm) (fit : (pointers s).fits) (h : Pointed p base s t) :
    ∃ u, Path base t (firstLog base s) u ∧ Filling p base s u 240 0 := by
  let c := (pointers s).count
  let a := (pointers s).hp.sample
  let v := size (pointers s) (view p s).byteAt
  let w := store p t (offset base 228) c 8 v
  obtain ⟨p224,a228⟩ := h.pos.store8 e h.count h.width (.inr (valid 11 (by decide)))
    (.inr (valid 24 (by decide))) 0 site224 (d:=c) (BitVec.add_zero _) (countGrant e) e.buffers.countAligned
  have obs : observe (offset base 224) 224 t = touch base 224 true c 8 := by
    simp only [observe,reg11 h.count];rfl
  rw [obs] at p224
  have same : ∀ b, ¬within c 8 b → (view p w).byteAt b = (view p t).byteAt b :=
    writeOutside e (countGrant e) e.buffers.count.bound v
  have count : Counted (bottom s) 1824 (pointers s) (view p s).byteAt (view p w).byteAt :=
    h.masked.counted e.buffers (wordValue e (countGrant e) v) same
  have slots := Sampled.slotsKept (u:=w) e h.slots
    (fun b off => same b fun hit => off (e.buffers.countInside hit))
  have pc : At p base s w 228 := a228
  have pkt : HasWord w 18 (buf s) := h.packet.stored
  obtain ⟨p228,a232⟩ := pc.load1 e pkt (.inr (valid 18 (by decide))) 5 (valid 5 (by decide))
    0 site228 (d:=buf s) (BitVec.add_zero _) (firstGrant fit) (Nat.mod_one _)
  have obs2 : observe (offset base 228) 228 w = touch base 228 false (buf s) 1 := by
    simp only [observe,reg18 pkt];rfl
  rw [obs2] at p228
  let x := (view p w).byteAt (buf s)
  let y := set w (offset base 232) 5 (x.setWidth 64)
  let z := store p y (offset base 236) a 8 (x.setWidth 64)
  have ptr : HasWord y 10 a := carried a232 h.dst.stored (by decide)
  obtain ⟨p232,a236⟩ := a232.store8 e ptr (written a232 (by decide)) (.inr (valid 10 (by decide)))
    (.inr (valid 5 (by decide))) 0 site232 (d:=a) (BitVec.add_zero _) (headGrant e)
    (e.buffers.child (Nat.le_refl _)).sampleAligned
  have obs3 : observe (offset base 232) 232 y = touch base 232 true a 8 := by
    simp only [observe,reg10 ptr];rfl
  erw [obs3] at p232
  have nextPos : At p base s z 236 := a236
  have away : ∀ b, ¬within a 8 b → (view p z).byteAt b = (view p w).byteAt b :=
    writeOutside (t:=y) (next:=offset base 236) e (headGrant e)
      (by have := e.buffers.dst.bound;omega) (x.setWidth 64)
  have saved := Sampled.slotsKept (u:=z) e slots (fun b off => away b (by unfold a;unfold within at off ⊢;omega))
  have data := count.beginWindow (u:=(view p z).byteAt) e.buffers fit
    (firstWritten (t:=y) (next:=offset base 236) e (headGrant e) x) away
  have r0 : HasWord z 2 (stack s) := (carried a232 h.sp.stored (by decide)).stored
  have r1 : HasWord z 18 (buf s) := (carried a232 h.packet.stored (by decide)).stored
  have r2 : HasWord z 19 (pn s) := (carried a232 h.off.stored (by decide)).stored
  have r3 : HasWord z 22 (work s) := (carried a232 h.scratch.stored (by decide)).stored
  have r4 : HasWord z 10 a := (carried a232 h.dst.stored (by decide)).stored
  have r5 : HasWord z 11 c := (carried a232 h.count.stored (by decide)).stored
  have r6 : HasWord z 12 (pointers s).hp.mask := (carried a232 h.mask.stored (by decide)).stored
  obtain ⟨p236,a240⟩ := nextPos.addReg e r1 r2 (.inr (valid 18 (by decide)))
    (.inr (valid 19 (by decide))) 6 (valid 6 (by decide)) site236
  exact ⟨_,p224.trans (p228.trans (p232.trans p236)),a240,
    carried a240 r0 (by decide),
    carried a240 r1 (by decide),
    carried a240 r2 (by decide),
    carried a240 r3 (by decide),
    carried a240 r4 (by decide),
    carried a240 r5 (by decide),
    carried a240 r6 (by decide),written a240 (by decide),saved,data⟩

end Quic.Unprotect.RISCV64
