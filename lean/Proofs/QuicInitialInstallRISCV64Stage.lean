import Proofs.QuicInitialInstallRISCV64Dispatch
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}

theorem stayed {d : BitVec (8*n)} (_a : At p base s (store p t next a n d) off)
    (h : HasWord t k v) : HasWord (store p t next a n d) k v := h.stored

theorem heldSlot {val : Address} (_a : At p base s (store p t next (slot s i) 8 val) off)
    (h : Held p base s t done) (e : Entry p base s perm) (len : done.length ≤ 96)
    (hi : i < 28) (lo : 26 ≤ i) : Held p base s (store p t next (slot s i) 8 val) done :=
  scratch e h len hi lo

structure Setup (p : Placement) (base : Address) (s t : RAMMachine) (done : List UInt8)
    (d : Direction) (off : Nat) : Prop where
  pos : At p base s t off
  held : Held p base s t done
  dest : HasWord t 10 (target base s d)
  src : HasWord t 11 (source p base s d)
  amount : HasWord t 12 48

def rxCountLog (base : Address) (s : RAMMachine) :=
  [touch base 68 true (slot s 26) 8,quiet base 70,touch base 72 true (slot s 27) 8]

theorem Setup.rxCount (r : Setup p base s t done d 68) (e : Entry p base s perm) (len : done.length ≤ 96) :
    ∃ u, Path base t (rxCountLog base s) u ∧ Counted p base s u done d 74 := by
  obtain ⟨a68,h68,dest,source0,amount⟩ := r
  obtain ⟨p68,a70⟩ := a68.store8 e h68.sp (amount) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 208 site68 (d:=slot s 26) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs68 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 68) 68 u = touch base 68 true (slot s 26) 8 := by
    rw [show slot s 26 = reg u .x2+208 by rw [reg2 sp];rfl];rfl
  rw [obs68 _ h68.sp] at p68
  have h70 := heldSlot a70 h68 e len (by decide) (by decide)
  have d := stayed a70 dest
  have source := stayed a70 source0
  obtain ⟨p70,a72⟩ := a70.addReg e (stayed a70 (amount)) d
    (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site70
  have h72 := heldSet a72 h70 (by decide)
  obtain ⟨p72,a74⟩ := a72.store8 e h72.sp (written a72 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 216 site72 (d:=slot s 27) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs72 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 72) 72 u = touch base 72 true (slot s 27) 8 := by
    rw [show slot s 27 = reg u .x2+216 by rw [reg2 sp];rfl];rfl
  rw [obs72 _ h72.sp] at p72
  have h74 := heldSlot a74 h72 e len (by decide) (by decide)
  refine ⟨_,p68.trans (p70.trans p72),⟨a74,h74,stayed a74 (carried a72 d (by decide)),
    stayed a74 (carried a72 source (by decide)),?_⟩⟩
  · exact (slotOther e (by decide : 27 < 28) (by decide : 26 < 28) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 26 < 28)) _)

def txCountLog (base : Address) (s : RAMMachine) :=
  [touch base 158 true (slot s 26) 8,quiet base 160,touch base 162 true (slot s 27) 8]

theorem Setup.txCount (r : Setup p base s t done d 158) (e : Entry p base s perm) (len : done.length ≤ 96) :
    ∃ u, Path base t (txCountLog base s) u ∧ Counted p base s u done d 164 := by
  obtain ⟨a158,h158,dest,source0,amount⟩ := r
  obtain ⟨p158,a160⟩ := a158.store8 e h158.sp (amount) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 208 site158 (d:=slot s 26) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs158 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 158) 158 u = touch base 158 true (slot s 26) 8 := by
    rw [show slot s 26 = reg u .x2+208 by rw [reg2 sp];rfl];rfl
  rw [obs158 _ h158.sp] at p158
  have h160 := heldSlot a160 h158 e len (by decide) (by decide)
  have d := stayed a160 dest
  have source := stayed a160 source0
  obtain ⟨p160,a162⟩ := a160.addReg e (stayed a160 (amount)) d
    (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site160
  have h162 := heldSet a162 h160 (by decide)
  obtain ⟨p162,a164⟩ := a162.store8 e h162.sp (written a162 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 216 site162 (d:=slot s 27) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs162 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 162) 162 u = touch base 162 true (slot s 27) 8 := by
    rw [show slot s 27 = reg u .x2+216 by rw [reg2 sp];rfl];rfl
  rw [obs162 _ h162.sp] at p162
  have h164 := heldSlot a164 h162 e len (by decide) (by decide)
  refine ⟨_,p158.trans (p160.trans p162),⟨a164,h164,stayed a164 (carried a162 d (by decide)),
    stayed a164 (carried a162 source (by decide)),?_⟩⟩
  · exact (slotOther e (by decide : 27 < 28) (by decide : 26 < 28) (by decide)).trans
      (storedWord e (slotGrant e (by decide : 26 < 28)) _)

end Quic.InitialInstall.RISCV64
