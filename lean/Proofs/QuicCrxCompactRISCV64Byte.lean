import Proofs.QuicCrxCompactRISCV64Store

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open Sail.ConcurrencyInterfaceV1.PreSail

theorem storeByteEffect (s : RAMMachine) (src dst : regidx) (word a physical : Word)
    (atDst : (rX_bits dst).run s = .ok a s) (atData : (rX_bits src).run s = .ok word s)
    (grant : OrdinaryByteWrite s a physical) :
    (execute_STORE 0 src dst 1).run s = .ok (.Retire_Success ()) (patchRAM s physical (word.truncate 8)) := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  have eq : a + (0 : Word) = a := BitVec.add_zero _
  have write := registerByteWrite dst (off := (0 : Word)) (physical := physical) atDst
    (by rw [eq]; exact grant) (word.truncate 8)
  simp only [execute_STORE, run_bind, run_pure, width, atData]
  erw [low, write]
  rfl

def putByte (m : Bytes) (p : Word) (v : BitVec 8) : Bytes := fun a => if a = p then v else m a

def Cursor.saveByte (c : Cursor l s i) (entry : Entered machine l s)
    (p : Word) (v : BitVec 8) (inside : (blockLoan (key l s)).Contains p) : Cursor l s (i+4) := by
  let patch := patchRAM c.stage (s.physicalAt p) v
  have fp : Framed s patch := frame_trans (afterStaging c.frame)
    (frame_patch _ _ _ _ (entry.1.writeUnprotected _ (.inr inside)))
  exact ⟨retired patch (offset l.actualEntry (i+4)),read_put _ _ _,c.stageComplete.put patch _ _,
    frame_trans fp (frame_put _ _ .PC _ (by simp [ScratchRegister])), c.shell⟩

@[simp] theorem Cursor.saveGet (c : Cursor l s i) (entry : Entered machine l s)
    (p : Word) (v : BitVec 8) (inside : (blockLoan (key l s)).Contains p) (g : G) :
    g.get (c.saveByte entry p v inside).cpu = g.get c.cpu := by
  change g.get (retired c.stage (offset l.actualEntry (i+4))) = _
  rw [retired,G.getPC,Cursor.stage,staged,G.getNextPC]

@[simp] theorem Cursor.saveBytes (c : Cursor l s i) (entry : Entered machine l s)
    (p : Word) (v : BitVec 8) (inside : (blockLoan (key l s)).Contains p) :
    liveByte s (c.saveByte entry p v inside).cpu = putByte (liveByte s c.cpu) p v := by
  funext a
  change ((patchRAM c.stage (s.physicalAt p) v).mem[(s.physicalAt a).toNat]?).getD 0 = _
  unfold putByte
  split
  next eq => rw [eq,patchRAM_at];rfl
  next ne =>
    have diff : (s.physicalAt a).toNat ≠ (s.physicalAt p).toNat := by
      intro same
      exact ne (entry.1.noSynonym _ (.inr inside) a (BitVec.eq_of_toNat_eq same.symm)).symm
    rw [patchRAM_outside _ _ _ _ diff]
    rfl

theorem readPayload (entry : Entered machine l s) (c : Cursor l s 152)
    (loc : Word) (address : G.a6.get c.cpu = loc)
    (inside : (blockLoan (key l s)).Contains loc) :
    Executes l s [readAt l.actualEntry 152 loc 1] c.cpu
      (c.write .t0 ((liveByte s c.cpu loc).setWidth 64)).cpu := by
  have written := G.t0.write c.stage ((liveByte s c.cpu loc).setWidth 64)
  exact loadByteStep entry c.frame 152 (by decide +kernel) c.pc (r 16) (r 5) 0
    G.t0.reg (by decide) loc (G.a6.get c.cpu) (by rw [address];exact BitVec.add_zero _)
    inside rfl (c.read (some .a6)) (c.stageRead (some .a6)) _ written

theorem writePayload (entry : Entered machine l s) (c : Cursor l s 156)
    (loc : Word) (address : G.a1.get c.cpu = loc)
    (inside : (blockLoan (key l s)).Contains loc) :
    Executes l s [writeAt l.actualEntry 156 loc 1] c.cpu
      (c.saveByte entry loc ((G.t0.get c.cpu).truncate 8) inside).cpu := by
  have ptr : (rX_bits (r 11)).run c.cpu = .ok loc c.cpu := by
    rw [←address];exact c.read (some .a1)
  have ptrStage : (rX_bits (r 11)).run c.stage = .ok loc c.stage := by
    rw [←address];exact c.stageRead (some .a1)
  have effect := storeByteEffect c.stage (r 5) (r 11) (G.t0.get c.cpu) loc (s.physicalAt loc)
    ptrStage (c.stageRead (some .t0)) (entry.1.byteGrant c.stage (afterStaging c.frame) loc inside)
  have obs : (observe (.STORE (0,r 5,r 11,1))).run c.cpu =
      .ok (writeAt l.actualEntry 156 loc 1) c.cpu := by
    have readPC : (get_arch_pc ()).run c.cpu = .ok (offset l.actualEntry 156) c.cpu :=
      run_read _ _ _ c.pc
    simp only [observe,run_bind,readPC,ptr,run_pure]
    have eq : loc + sign_extend (m := 64) (0 : BitVec 12) = loc := BitVec.add_zero _
    rw [eq];rfl
  exact stepOne entry c.frame 156 (by decide +kernel) c.pc _ rfl _ _ obs effect
    (read_put _ _ _)

end Quic.CrxCompact.RISCV64
