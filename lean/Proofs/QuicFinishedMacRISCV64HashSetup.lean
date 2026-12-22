import Proofs.QuicFinishedMacRISCV64Expand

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



structure Entered (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (hashPC base)
  ra : t.regs.get? .x1 = some (offset base 94)
  arg : t.regs.get? .x10 = some (tls s)
  held : Resident p s t
  frame : Frame s t (writes p s)
  effect : Expanded (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt

def hashLog (base : Address) := [quiet base 88,quiet base 90]

theorem enterHash (e : Entry p base s perm) (r : Derived p base s t) :
    ∃ u, Path base t (hashLog base) u ∧ Entered p base s u := by
  obtain ⟨p88,a90⟩ := r.pos.addReg e (zero _) r.held.tlsPtr (.inl rfl) (.inr (valid 18 (by decide)))
    10 (valid 10 (by decide)) site88
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p88 a90
  have eq : offset base 90 + (-570 : BitVec 21).signExtend 64 = hashPC base := by
    change base + 90 + (-570 : Address) = base-480
    bv_omega
  obtain ⟨p90,pc,ra,f⟩ := a90.call e (-570) site90 eq (subEven (i:=480) e (by decide))
  exact ⟨_,p88.trans p90,pc,ra,(written a90 (by decide)).call (by decide),
    (r.held.set (by decide : tempReg 10)).call,f,r.effect⟩

theorem Entered.tlsEq (r : Entered p base s t) : tlsPointer t = tls s := by
  simp [tlsPointer,r.arg]

theorem Entered.linkEq (r : Entered p base s t) : link t = offset base 94 := by
  simp [link,r.ra]

theorem Entered.entry (r : Entered p base s t) (g : Grants p base s perm) :
    Native.Entry p (hashPC base) t perm :=
  g.hash t r.frame r.effect.frame r.pc r.held.spEq r.tlsEq r.ra r.held.init

theorem Entered.countEq (r : Entered p base s t) (e : Entry p base s perm) :
    Native.countAt p t = count p s := by
  unfold Native.countAt count
  rw [r.tlsEq,BitVec.add_assoc]
  apply congrArg BitVec.toNat
  apply mapped_agrees
  intro j hj
  change (view p t).byteAt (offset (tls s) 720 + BitVec.ofNat 64 j) =
    (view p s).byteAt (offset (tls s) 720 + BitVec.ofNat 64 j)
  rw [addOffset]
  exact r.effect.frame _ (e.buffers.tls.away (by omega))

theorem Entered.digestEq (r : Entered p base s t) (e : Entry p base s perm) :
    (Quic.TlsHash.RISCV64.digest p t (tlsPointer t+704)).toList =
      Quic.MessageHash.hashed (Quic.MessageHash.payload (view p t).byteAt (tls s) (count p s)) := by
  change (EthLib.Cryptography.Hash.Sha256.hash32
    (dataBytes p t (tlsPointer t+704+24) (Native.countAt p t)).toByteArray).toList = _
  rw [r.countEq e,r.tlsEq,BitVec.add_assoc (tls s) 704 24]
  rfl

end Quic.FinishedMac.RISCV64
