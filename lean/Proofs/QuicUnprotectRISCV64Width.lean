import Proofs.QuicUnprotectFields
import Proofs.QuicUnprotectRISCV64Pair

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





open Quic.HeapFree.RISCV64 (Condition)

theorem At.diff (h : At p base s t 188) (e : Entry p base s perm)
    (l : HasWord t 5 x) (rgt : HasWord t 6 y) :
    let u := set t (offset base 192) 5 (x ^^^ y)
    Path base t [quiet base 188] u ∧ At p base s u 192 := by
  apply h.setReg e site188
  have ra := stage_reads (offset base 192) _ _ (.inr (valid _ (by decide))) l
  have rb := stage_reads (offset base 192) _ _ (.inr (valid _ (by decide))) rgt
  change (rX_bits (r 5)).run _ = _ at ra
  change (rX_bits (r 6)).run _ = _ at rb
  change (execute_RTYPE (r 6) (r 5) (r 5) .XOR).run (stage t (offset base 192)) = _
  simp only [execute_RTYPE,run_bind,ra,rb,run_pure]
  erw [xregWrite _ 5 (valid _ (by decide)) _]
  rfl

structure Sized (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 200
  sp : HasWord t 2 (stack s)
  packet : HasWord t 18 (buf s)
  off : HasWord t 19 (pn s)
  scratch : HasWord t 22 (work s)
  width : HasWord t 24 (size (pointers s) (view p s).byteAt)
  slots : Slots p s t
  masked : Masked (bottom s) 1824 (pointers s) (view p s).byteAt (view p t).byteAt

def widthLog (base : Address) (s : RAMMachine) :=
  [quiet base 170,touch base 172 false (buf s) 1,quiet base 176,quiet base 178,
   quiet base 182,touch base 184 false (work s+3384) 1,quiet base 188,quiet base 192,quiet base 196]

theorem firstGrant (fit : (pointers s).fits) : writeAt p s (buf s) 1 := by
  change (pn s).toNat+20 ≤ (total s).toNat at fit
  exact .inr (.inl ⟨.inl rfl,0,by omega,(BitVec.add_zero _).symm,Nat.mod_one _⟩)

theorem maskGrant (s : RAMMachine) : writeAt p s (work s+3384) 1 := by
  refine .inr (.inr ⟨.inl rfl,16,by decide,?_,Nat.mod_one _⟩)
  rw [offset,BitVec.add_assoc];rfl

theorem widthPath (e : Entry p base s perm) (h : Resumed p base s t) (fit : (pointers s).fits) :
    ∃ u, Path base t (widthLog base s) u ∧ Sized p base s u := by
  obtain ⟨p170,a172⟩ := h.pos.branch (dest:=330) e h.zero (.inr (valid 10 (by decide)))
    (zero _) (.inl rfl) .ne 160 site170 (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Condition.holds,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] at p170 a172
  obtain ⟨p172,a176⟩ := a172.load1 e h.packet.skip (.inr (valid 18 (by decide))) 5 (valid 5 (by decide))
    0 site172 (d:=buf s) (BitVec.add_zero _) (firstGrant fit) (Nat.mod_one _)
  have obs {z : RAMMachine} (pkt : HasWord z 18 (buf s)) :
      observe (offset base 172) 172 z = touch base 172 false (buf s) 1 := by
    simp only [observe,reg18 pkt];rfl
  erw [obs h.packet.skip] at p172
  obtain ⟨p176,a178⟩ := a176.upper e site176
  obtain ⟨p178,a182⟩ := a178.addi e (written a178 (by decide)) (.inr (valid 6 (by decide)))
    6 (valid 6 (by decide)) (-712) site178
  obtain ⟨p182,a184⟩ := a182.addReg e (written a182 (by decide))
    (carried a182 (carried a178 (carried a176 h.scratch.skip (by decide)) (by decide)) (by decide))
    (.inr (valid 6 (by decide))) (.inr (valid 22 (by decide))) 6 (valid 6 (by decide)) site182
  have addr : (4096:Address) + sign_extend (m:=64) (-712 : BitVec 12) + work s = work s+3384 := by
    rw [BitVec.add_comm _ (work s)];rfl
  rw [addr] at p182 a184
  have maskObs {z : RAMMachine} (ptr : HasWord z 6 (work s+3384)) :
      observe (offset base 184) 184 z = touch base 184 false (work s+3384) 1 := by
    simp only [observe,reg6 ptr];rfl
  obtain ⟨p184,a188⟩ := a184.load1 e (written a184 (by decide)) (.inr (valid 6 (by decide)))
    6 (valid 6 (by decide)) 0 site184 (d:=work s+3384) (BitVec.add_zero _) (maskGrant _) (Nat.mod_one _)
  erw [maskObs (written a184 (by decide))] at p184
  obtain ⟨p188,a192⟩ := a188.diff e (carried a188 (carried a184 (carried a182 (carried a178 (written a176 (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
    (written a188 (by decide))
  obtain ⟨p192,a196⟩ := a192.andi e (written a192 (by decide)) (valid 5 (by decide)) 3 site192
  obtain ⟨p196,a200⟩ := a196.addi e (written a196 (by decide)) (.inr (valid 5 (by decide)))
    24 (valid 24 (by decide)) 1 site196
  refine ⟨_,(p170.trans (p172.trans (p176.trans (p178.trans (p182.trans (p184.trans (p188.trans (p192.trans p196)))))))),a200,
    (carried a200 (carried a196 (carried a192 (carried a188 (carried a184 (carried a182 (carried a178 (carried a176 h.sp.skip (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a200 (carried a196 (carried a192 (carried a188 (carried a184 (carried a182 (carried a178 (carried a176 h.packet.skip (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a200 (carried a196 (carried a192 (carried a188 (carried a184 (carried a182 (carried a178 (carried a176 h.off.skip (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),
    (carried a200 (carried a196 (carried a192 (carried a188 (carried a184 (carried a182 (carried a178 (carried a176 h.scratch.skip (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)),?_,h.slots,h.masked⟩
  rw [←h.masked.width e.buffers fit,lowWidth,BitVec.setWidth_xor]
  exact written a200 (by decide)

#print axioms widthPath
end Quic.Unprotect.RISCV64
