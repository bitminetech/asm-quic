import Proofs.QuicCrxCompactRISCV64Rollback

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open Quic.RISCV64.WordRAM

theorem metadataInSpace (entry : Entered machine l s) (validWord : MetadataWord (key l s) p)
    (j : Nat) (bound : j < 8) : (spaceLoan (key l s)).Contains (offset p j) := by
  have valid := entry.2.1.spaceValid
  change (key l s).space.toNat + 496 ≤ 2^64 at valid
  obtain ⟨_,lo,hi⟩ := validWord
  change (offset (key l s).space 400).toNat ≤ p.toNat at lo
  change p.toNat + 8 ≤ (offset (key l s).space 400).toNat + 88 at hi
  rw [offsetNat _ _ (by omega)] at lo hi
  change (key l s).space.toNat ≤ (offset p j).toNat ∧
    (offset p j).toNat < (key l s).space.toNat + 496
  rw [offsetNat _ _ (by omega)]
  omega

theorem guestPatchWord (entry : Entered machine l s) (validWord : MetadataWord (key l s) p)
    (m : RAMMachine) (v : Word) :
    liveByte s (patchWord m (s.physicalAt p) v) = encodeWord (liveByte s m) p v := by
  funext a
  let j := (a-p).toNat
  have plus : offset p j = a := by unfold j offset; rw [BitVec.ofNat_toNat]; bv_omega
  have contig := entry.1.wordContiguous p validWord
  unfold encodeWord
  dsimp only
  split
  next inside =>
    have op := patchWord_byte m (s.physicalAt p) v j inside
    have phys : s.physicalAt a = s.physicalAt p + BitVec.ofNat 64 j := by
      exact (congrArg s.physicalAt plus.symm).trans (contig j inside)
    unfold liveByte
    rw [phys,op]
    rfl
  next outside =>
    have distinct (i : Nat) (bound : i < 8) :
        (s.physicalAt a).toNat ≠ (s.physicalAt p + BitVec.ofNat 64 i).toNat := by
      intro same
      have eq := entry.1.noSynonym _ (.inl (metadataInSpace entry validWord i bound)) a
        ((contig i bound).trans (BitVec.eq_of_toNat_eq same.symm))
      have low : (a-p).toNat = i := by
        rw [←eq,offset,show p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i by bv_omega,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    unfold liveByte
    rw [patchWord_outside _ _ _ _ distinct]

theorem wordShell (m : RAMMachine) (phys v : Word) : Shell m (patchWord m phys v) := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing m with
  | nil => rfl
  | cons i is ih =>
    exact Shell.trans (b := patchRAM m (phys + BitVec.ofNat 64 i) ((v >>> (8 * i)).setWidth 8)) rfl (ih _)

def Cursor.store (c : Cursor l s i) (entry : Entered machine l s) (p v : Word)
    (validWord : MetadataWord (key l s) p) : Cursor l s (i+4) := by
  let patch := patchWord c.stage (s.physicalAt p) v
  have fp : Framed s patch := by
    apply frame_trans (afterStaging c.frame)
    apply frame_patchWord
    intro j bound
    have sep := entry.1.writeUnprotected _ (.inl (metadataInSpace entry validWord j bound))
    rw [entry.1.wordContiguous _ validWord j bound] at sep
    exact sep
  have defined : Complete patch := by
    intro g
    unfold patch
    rw [regsPatch]
    exact c.stageComplete g
  exact ⟨retired patch (offset l.actualEntry (i+4)),read_put _ _ _,defined.put _ _ _,
    frame_trans fp (frame_put _ _ .PC _ (by simp [ScratchRegister])),
    c.shell.trans (Shell.trans (b := c.stage) rfl
      (Shell.trans (b := patch) (wordShell c.stage (s.physicalAt p) v) rfl))⟩

@[simp] theorem Cursor.storeGet (c : Cursor l s i) (entry : Entered machine l s)
    (p v : Word) (validWord : MetadataWord (key l s) p) (g : G) :
    g.get (c.store entry p v validWord).cpu = g.get c.cpu := by
  change g.get (retired (patchWord c.stage (s.physicalAt p) v) _) = _
  rw [retired,G.getPC]
  have unchanged : g.get (patchWord c.stage (s.physicalAt p) v) = g.get c.stage := by
    unfold G.get
    rw [regsPatch]
  rw [unchanged,Cursor.stage,staged,G.getNextPC]

@[simp] theorem Cursor.storeBytes (c : Cursor l s i) (entry : Entered machine l s)
    (p v : Word) (validWord : MetadataWord (key l s) p) :
    liveByte s (c.store entry p v validWord).cpu = encodeWord (liveByte s c.cpu) p v :=
  guestPatchWord entry validWord c.stage v

theorem Cursor.storeStepAt (c : Cursor l s i) (entry : Entered machine l s) (site : i ∈ offsets)
    (src : Option G) (base : G) (imm : BitVec 12) (p v : Word)
    (addr : base.get c.cpu + sign_extend (m := 64) imm = p)
    (validWord : MetadataWord (key l s) p)
    (val : srcValue c.cpu src = v)
    (dec : decodedAt i = .STORE (imm,srcIndex src,.Regidx base.index,8)) :
    Executes l s [writeAt l.actualEntry i p 8] c.cpu (c.store entry p v validWord).cpu := by
  subst v
  exact storeStep entry c.frame i site c.pc _ _ imm p _ _ addr validWord dec
    (c.read (some base)) (c.stageRead (some base)) (c.stageRead src)

end Quic.CrxCompact.RISCV64
