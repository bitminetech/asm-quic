import Proofs.QuicInitialKeysRISCV64Reject
noncomputable section
namespace Quic.InitialKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def launchLog (base : Address) (s : RAMMachine) :=
  initLog base s ++ [quiet base 44,quiet base 46,quiet base 48]

structure Issued (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (childPC base)
  frame : Frame s t (writes p s)
  held : Held p s t
  output : HasWord t 10 (dst s)
  source : HasWord t 11 (cid s)
  ret : t.regs.get? .x1 = some (offset base 52)

theorem childAligned (e : Entry p base s perm) : (childPC base).toNat % 4 = 0 := by
  have := e.aligned
  simp [childPC,BitVec.toNat_add];omega

theorem launch (e : Entry p base s perm) (ok : count p s ≤ 20) :
    ∃ t, Path base s (launchLog base s) t ∧ Issued p base s t := by
  obtain ⟨t,path,h⟩ := test e
  have pc := h.pos
  rw [if_pos ok] at pc
  obtain ⟨p44,b⟩ := pc.addReg e (zero _) h.kept.outPtr (.inl rfl) (.inr (valid 18 (by decide)))
    10 (valid 10 (by decide)) site44
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p44 b
  have keep := heldSet b h.kept (by decide)
  obtain ⟨p46,c⟩ := b.addReg e (zero _) keep.cidPtr (.inl rfl) (.inr (valid 9 (by decide)))
    11 (valid 11 (by decide)) site46
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p46 c
  have ready := heldSet c keep (by decide)
  have dest : offset base 48 + (48 : BitVec 21).signExtend 64 = childPC base := by
    unfold offset;rw [BitVec.add_assoc];rfl
  have al := childAligned e
  obtain ⟨p48,pos,ret,frame⟩ := c.call e 48 site48 dest (by omega)
  exact ⟨_,path.trans (p44.trans (p46.trans p48)),pos,frame,ready.call,
    (carried c (written b (by decide)) (by decide)).call (by decide),
    (written c (by decide)).call (by decide),ret⟩

#print axioms launch
end Quic.InitialKeys.RISCV64
