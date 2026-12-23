import Expected.QuicUnprotectRISCV64Return
import Proofs.QuicUnprotectRISCV64After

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

theorem packetSlots (e : Entry p base s perm) (h : Slots p s t)
    (hit : within (pointers s).buf (pointers s).total.toNat a)
    (same : ∀ b, b ≠ a → (view p u).byteAt b = (view p t).byteAt b) : Slots p s u := by
  intro j hj
  refine Eq.trans ?_ (h j hj)
  apply mapped_agrees
  intro k hk
  apply same
  intro eq
  apply e.buffers.packet.apart _ hit
  rw [← eq]
  apply narrow e
  change within _ _ (atByte (atByte (stack s) (8*j)) k)
  rw [plus];exact (floor e).absolute (by omega)

structure Sending (p : Placement) (base : Address) (s t : RAMMachine) (pc k : Nat) : Prop where
  pos : At p base s t pc
  sp : HasWord t 2 (stack s)
  packet : HasWord t 18 (buf s)
  source : HasWord t 5 (pointers s).hp.sample
  window : HasWord t 6 (pointers s).window
  slots : Slots p s t
  data : Scattering (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt k

def sendStart (base : Address) := [quiet base 276,quiet base 278,quiet base 282,quiet base 284]

theorem beginSend (e : Entry p base s perm) (h : Unmasked p base s t) :
    ∃ u, Path base t (sendStart base) u ∧ Sending p base s u 288 0 := by
  obtain ⟨p276,a278⟩ := h.pos.upper5 e site276
  obtain ⟨p278,a282⟩ := a278.addi e (written a278 (by decide)) (.inr (valid 5 (by decide)))
    5 (valid 5 (by decide)) (-728) site278
  obtain ⟨p282,a284⟩ := a282.addReg e (written a282 (by decide)) (carried a282 (carried a278 h.scratch (by decide)) (by decide))
    (.inr (valid 5 (by decide))) (.inr (valid 22 (by decide))) 5 (valid 5 (by decide)) site282
  have addr : (4096:Address) + sign_extend (m:=64) (-728 : BitVec 12) + work s = work s+3368 := by
    rw [BitVec.add_comm _ (work s)];rfl
  rw [addr] at p282 a284
  obtain ⟨p284,a288⟩ := a284.addReg e
    (carried a284 (carried a282 (carried a278 h.packet (by decide)) (by decide)) (by decide))
    (carried a284 (carried a282 (carried a278 h.off (by decide)) (by decide)) (by decide))
    (.inr (valid 18 (by decide))) (.inr (valid 19 (by decide))) 6 (valid 6 (by decide)) site284
  exact ⟨_,p276.trans (p278.trans (p282.trans p284)),a288,
    (carried a288 (carried a284 (carried a282 (carried a278 h.sp (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a288 (carried a284 (carried a282 (carried a278 h.packet (by decide)) (by decide)) (by decide)) (by decide)),
    carried a288 (written a284 (by decide)) (by decide),written a288 (by decide),h.slots,h.data⟩

def sendLog0 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 288 false (atByte (pointers s).hp.sample (1+0)) 1,
   touch base 292 true (atByte (pointers s).window 0) 1]

theorem send0 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Sending p base s t 288 0) :
    ∃ u, Path base t (sendLog0 base s) u ∧ Sending p base s u 296 1 := by
  let a := atByte (pointers s).hp.sample (1+0)
  let b := atByte (pointers s).window 0
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.source (.inr (valid 5 (by decide))) 7 (valid 7 (by decide))
    1 site288 (d:=a) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 288) 288 t = touch base 288 false a 1 := by
    simp only [observe,reg5 h.source];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 292) 7 (x.setWidth 64)
  let z := store p y (offset base 296) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 6 (pointers s).window := carried pos h.window (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 6 (by decide))) (.inr (valid 7 (by decide))) 0 site292
    (d:=b) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 292) 292 y = touch base 292 true b 1 := by
    simp only [observe,reg6 ptr];simp [touch,b,atByte]
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 296) e (windowGrant fit (i:=0) (by decide)) _
  have slots := packetSlots (u:=z) (a:=b) e h.slots
    (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.source (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def sendLog1 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 296 false (atByte (pointers s).hp.sample (1+1)) 1,
   touch base 300 true (atByte (pointers s).window 1) 1]

theorem send1 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Sending p base s t 296 1) :
    ∃ u, Path base t (sendLog1 base s) u ∧ Sending p base s u 304 2 := by
  let a := atByte (pointers s).hp.sample (1+1)
  let b := atByte (pointers s).window 1
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.source (.inr (valid 5 (by decide))) 7 (valid 7 (by decide))
    2 site296 (d:=a) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 296) 296 t = touch base 296 false a 1 := by
    simp only [observe,reg5 h.source];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 300) 7 (x.setWidth 64)
  let z := store p y (offset base 304) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 6 (pointers s).window := carried pos h.window (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 6 (by decide))) (.inr (valid 7 (by decide))) 1 site300
    (d:=b) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 300) 300 y = touch base 300 true b 1 := by
    simp only [observe,reg6 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 304) e (windowGrant fit (i:=1) (by decide)) _
  have slots := packetSlots (u:=z) (a:=b) e h.slots
    (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.source (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def sendLog2 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 304 false (atByte (pointers s).hp.sample (1+2)) 1,
   touch base 308 true (atByte (pointers s).window 2) 1]

theorem send2 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Sending p base s t 304 2) :
    ∃ u, Path base t (sendLog2 base s) u ∧ Sending p base s u 312 3 := by
  let a := atByte (pointers s).hp.sample (1+2)
  let b := atByte (pointers s).window 2
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.source (.inr (valid 5 (by decide))) 7 (valid 7 (by decide))
    3 site304 (d:=a) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 304) 304 t = touch base 304 false a 1 := by
    simp only [observe,reg5 h.source];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 308) 7 (x.setWidth 64)
  let z := store p y (offset base 312) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 6 (pointers s).window := carried pos h.window (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 6 (by decide))) (.inr (valid 7 (by decide))) 2 site308
    (d:=b) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 308) 308 y = touch base 308 true b 1 := by
    simp only [observe,reg6 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 312) e (windowGrant fit (i:=2) (by decide)) _
  have slots := packetSlots (u:=z) (a:=b) e h.slots
    (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.source (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def sendLog3 (base : Address) (s : RAMMachine) : List Event :=
  [touch base 312 false (atByte (pointers s).hp.sample (1+3)) 1,
   touch base 316 true (atByte (pointers s).window 3) 1]

theorem send3 (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Sending p base s t 312 3) :
    ∃ u, Path base t (sendLog3 base s) u ∧ Sending p base s u 320 4 := by
  let a := atByte (pointers s).hp.sample (1+3)
  let b := atByte (pointers s).window 3
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.source (.inr (valid 5 (by decide))) 7 (valid 7 (by decide))
    4 site312 (d:=a) rfl (sampleGrant (by decide)) (Nat.mod_one _)
  have obs : observe (offset base 312) 312 t = touch base 312 false a 1 := by
    simp only [observe,reg5 h.source];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 316) 7 (x.setWidth 64)
  let z := store p y (offset base 320) b 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 6 (pointers s).window := carried pos h.window (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 6 (by decide))) (.inr (valid 7 (by decide))) 3 site316
    (d:=b) rfl (windowGrant fit (by decide)) (Nat.mod_one _)
  have obs2 : observe (offset base 316) 316 y = touch base 316 true b 1 := by
    simp only [observe,reg6 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ b → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 320) e (windowGrant fit (i:=3) (by decide)) _
  have slots := packetSlots (u:=z) (a:=b) e h.slots
    (e.buffers.inPacket fit (inside (e.buffers.window fit).bound (by decide))) same
  refine ⟨z,rd.trans wr,done,
    (carried pos h.sp (by decide)).stored,
    (carried pos h.packet (by decide)).stored,
    (carried pos h.source (by decide)).stored,
    (carried pos h.window (by decide)).stored,
    slots,h.data.push e.buffers fit (by decide) ?_ same⟩
  change (view p z).byteAt b = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

end Quic.Unprotect.RISCV64
