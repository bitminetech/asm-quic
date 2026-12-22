import Proofs.QuicFinishedMacRISCV64Copy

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



structure Launched (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (routinePC base Crypto.HMACSHA256.RISCV64.entry)
  ra : t.regs.get? .x1 = some (offset base 192)
  held : Resident p s t
  frame : Frame s t (writes p s)
  key : t.regs.get? .x10 = some (slot s 14)
  msg : t.regs.get? .x11 = some (slot s 21)
  buf : t.regs.get? .x12 = some (slot s 28)
  mac : t.regs.get? .x13 = some (dst s)
  capacity : rd p t (slot s 28) = 160
  effect : Staged (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt

def launchLog (base : Address) (s : RAMMachine) :=
  [touch base 124 false (slot s 49) 8,quiet base 126,quiet base 174,touch base 178 true (slot s 28) 8,
    quiet base 180,quiet base 182,quiet base 184,quiet base 186,quiet base 188]

structure Reserved (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 180
  held : Resident p s t
  capacity : rd p t (slot s 28) = 160
  effect : Staged (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt

theorem reserve (r : Copied p base s t) (e : Entry p base s perm) :
    ∃ u, Path base t ((launchLog base s).take 4) u ∧ Reserved p base s u := by
  obtain ⟨p124,a126⟩ := r.pos.load8 e r.held.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    392 site124 (d:=slot s 49) rfl (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs : observe (offset base 124) 124 t = touch base 124 false (slot s 49) 8 := by
    rw [show slot s 49 = reg t .x2+392 by rw [reg2 r.held.sp];rfl];rfl
  rw [obs] at p124
  have h126 := resSet a126 r.held (by decide)
  obtain ⟨p126,a174⟩ := a126.go e 48 site126 (dest:=174) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  obtain ⟨p174,a178⟩ := a174.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 160 site174
  rw [show (0 : Address) + sign_extend (m:=64) (160 : BitVec 12) = 160 from BitVec.zero_add _] at p174 a178
  have h178 := resSet a178 h126.jump (by decide)
  obtain ⟨p178,a180⟩ := a178.store8 e h178.sp (written a178 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 224 site178 (d:=slot s 28) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs178 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 178) 178 u = touch base 178 true (slot s 28) 8 := by
    rw [show slot s 28 = reg u .x2+224 by rw [reg2 sp];rfl];rfl
  rw [obs178 _ h178.sp] at p178
  have h180 := resSave a180 h178 e (by decide) (by decide)
  have d180 := stableSave a180 e (by decide) (by decide)
  refine ⟨_,p124.trans (p126.trans (p174.trans p178)),a180,h180,?_,?_⟩
  · exact storedWord e (slotGrant e (by decide : 28 < 50)) 160
  · apply d180.staged e
    exact r.effect

theorem launch (r : Copied p base s t) (e : Entry p base s perm) :
    ∃ u, Path base t (launchLog base s) u ∧ Launched p base s u := by
  obtain ⟨v,run,h⟩ := reserve r e
  have a180 := h.pos
  have h180 := h.held
  obtain ⟨p180,a182⟩ := a180.addi e h180.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site180
  have h182 := resSet a182 h180 (by decide)
  obtain ⟨p182,a184⟩ := a182.addi e h182.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 168 site182
  have h184 := resSet a184 h182 (by decide)
  obtain ⟨p184,a186⟩ := a184.addi e h184.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 224 site184
  have h186 := resSet a186 h184 (by decide)
  obtain ⟨p186,a188⟩ := a186.addReg e (zero _) h186.outPtr (.inl rfl) (.inr (valid 20 (by decide)))
    13 (valid 13 (by decide)) site186
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p186 a188
  have h188 := resSet a188 h186 (by decide)
  have eq : offset base 188 + (48180 : BitVec 21).signExtend 64 = offset base 48368 := by
    change base + 188 + 48180 = base + 48368
    bv_omega
  obtain ⟨p188,pc,ra,f⟩ := a188.call e 48180 site188 eq (addEven e (by decide))
  refine ⟨_,run.trans (p180.trans (p182.trans (p184.trans (p186.trans p188)))),
    ?_,ra,h188.call,f,?_,?_,?_,?_,?_,?_⟩
  · rw [pc]
    change some (base+48368) = some (base+48368+0)
    exact congrArg some (BitVec.add_zero _).symm
  · exact (carried a188 (carried a186 (carried a184 (written a182 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
  · exact (carried a188 (carried a186 (written a184 (by decide)) (by decide)) (by decide)).call (by decide)
  · exact (carried a188 (written a186 (by decide)) (by decide)).call (by decide)
  · exact (written a188 (by decide)).call (by decide)
  · exact h.capacity
  · exact h.effect

end Quic.FinishedMac.RISCV64
