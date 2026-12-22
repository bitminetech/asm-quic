import Proofs.QuicFinishedMacRISCV64Keep

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



theorem stayed {d : BitVec (8*n)} (_a : At p base s (store p t next a n d) off)
    (h : HasWord t k v) : HasWord (store p t next a n d) k v := h.stored

structure Counted (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 110
  held : Resident p s t
  dst : HasWord t 10 (offset (stack s) 192)
  fromAddr : HasWord t 11 (tls s+616)
  count : rd p t (slot s 48) = 32
  effect : Hashed (bottom s) 1920 (pointers base s) (RISCV64.count p s) (view p s).byteAt (view p t).byteAt

def countLog (base : Address) (s : RAMMachine) :=
  [quiet base 94,quiet base 96,quiet base 100,touch base 104 true (slot s 48) 8,
    quiet base 106,touch base 108 true (slot s 49) 8]

theorem setCount (r : Digested p base s t) (e : Entry p base s perm) :
    ∃ u, Path base t (countLog base s) u ∧ Counted p base s u := by
  obtain ⟨p94,a96⟩ := r.pos.addi e r.held.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 192 site94
  have h96 := resSet a96 r.held (by decide)
  obtain ⟨p96,a100⟩ := a96.addi e h96.tlsPtr (.inr (valid 18 (by decide))) 11 (valid 11 (by decide)) 616 site96
  have h100 := resSet a100 h96 (by decide)
  obtain ⟨p100,a104⟩ := a100.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 32 site100
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p100 a104
  have h104 := resSet a104 h100 (by decide)
  obtain ⟨p104,a106⟩ := a104.store8 e h104.sp (written a104 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 384 site104 (d:=slot s 48) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs104 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 104) 104 u = touch base 104 true (slot s 48) 8 := by
    rw [show slot s 48 = reg u .x2+384 by rw [reg2 sp];rfl];rfl
  rw [obs104 _ h104.sp] at p104
  have h106 := resSave a106 h104 e (by decide) (by decide)
  have d106 := stableSave a106 e (by decide) (by decide)
  have d := stayed a106 (carried a104 (carried a100 (written a96 (by decide)) (by decide)) (by decide))
  have src := stayed a106 (carried a104 (written a100 (by decide)) (by decide))
  obtain ⟨p106,a108⟩ := a106.addReg e (stayed a106 (written a104 (by decide))) d
    (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site106
  have h108 := resSet a108 h106 (by decide)
  obtain ⟨p108,a110⟩ := a108.store8 e h108.sp (written a108 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 392 site108 (d:=slot s 49) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs108 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 108) 108 u = touch base 108 true (slot s 49) 8 := by
    rw [show slot s 49 = reg u .x2+392 by rw [reg2 sp];rfl];rfl
  rw [obs108 _ h108.sp] at p108
  have h110 := resSave a110 h108 e (by decide) (by decide)
  have d110 := stableSave a110 e (by decide) (by decide)
  refine ⟨_,p94.trans (p96.trans (p100.trans (p104.trans (p106.trans p108)))),a110,h110,
    stayed a110 (carried a108 d (by decide)),stayed a110 (carried a108 src (by decide)),?_,
    d110.hashed e (d106.hashed e r.effect)⟩
  exact (slotOther e (by decide : 49 < 50) (by decide : 48 < 50) (by decide)).trans
    (storedWord e (slotGrant e (by decide : 48 < 50)) 32)

end Quic.FinishedMac.RISCV64
