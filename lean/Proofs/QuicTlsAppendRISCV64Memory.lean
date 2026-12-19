import Proofs.QuicTlsAppendRISCV64Scalar
import Std.Tactic.BVDecide

noncomputable section
namespace Quic.TlsAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private theorem executeStore (s t : RAMMachine) (src dst : regidx) (imm : BitVec 12) (data : Word)
    (read : (rX_bits src).run s = .ok data s)
    (write : (vmem_write dst (sign_extend (m := 64) imm) 8 data (.Store .Data)
      false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem storeMapped (s : RAMMachine) (src base : regidx)
    (imm : BitVec 12) (ptr physical data : Word)
    (pointer : (rX_bits base).run s = .ok ptr s)
    (source : (rX_bits src).run s = .ok data s)
    (lease : OrdinaryWordWrite s (ptr + sign_extend (m := 64) imm) physical)
    (aligned : (ptr + sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_STORE imm src base 8).run s = .ok (.Retire_Success ()) (patchWord s physical data) := by
  have unm := lease.unmasked
  have writes := virtualWordWrite lease aligned data
  have access : (vmem_write base (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
    simp only [EStateM.run] at pointer unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact executeStore s _ src base imm data source access

theorem patchRegs (m : RAMMachine) (p w : Word) : (patchWord m p w).regs = m.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih]; rfl


def loadAddress (cpu : RAMMachine) (base : G) (a : BitVec 12) : Word :=
  base.get cpu + sign_extend a

def loadResult (s : Guest) (cpu : RAMMachine) (ptr : Word) (byte : Bool) : Word :=
  if byte then (mappedBytes (view s cpu) ptr 1).zeroExtend 64
  else mappedBytes (view s cpu) ptr 8

theorem Cursor.load (c : Cursor l s i)
    (entry : Loaded l s) (hi : i ∈ offsets) (a : BitVec 12) (b d : G) (byte : Bool)
    (scope : ReadScope (key l s) (loadAddress c.cpu b a) (if byte then 1 else 8))
    (align : (loadAddress c.cpu b a).toNat % (if byte then 1 else 8) = 0)
    (decoded : decodedAt i = .LOAD (a, .Regidx b.index, .Regidx d.index, byte, if byte then 1 else 8)) :
    Segment (continuation l) c.cpu
      [readAt l.actualEntry i (loadAddress c.cpu b a) (if byte then 1 else 8)]
      (c.writeStage 4 d (loadResult s c.cpu (loadAddress c.cpu b a) byte)).cpu := by
  let stage := c.stage 4
  have framed := c.stageFrame 4
  have dst : b.get stage + sign_extend a = loadAddress c.cpu b a := by
    unfold loadAddress stage Cursor.stage
    rw [b.getNextPC]
  have src := b.read stage (c.stageComplete 4)
  obtain ⟨status, old, mp⟩ := entry.mstatus
  have atStatus : stage.regs.get? .mstatus = some status := by
    rw [← framed.regs .mstatus (by simp [ScratchRegister])]
    exact old
  have user : stage.regs.get? .cur_privilege = some .User := by
    rw [← framed.regs .cur_privilege (by simp [ScratchRegister])]
    exact entry.user
  obtain ⟨mode, translation⟩ := entry.mode stage framed.regs
  obtain ⟨ram, unmasked⟩ := entry.readGrant stage framed _ _ scope
  rw [← dst] at ram unmasked align
  have seen : (observe (.LOAD (a, .Regidx b.index, .Regidx d.index, byte, if byte then 1 else 8))).run c.cpu =
      .ok (readAt l.actualEntry i (loadAddress c.cpu b a) (if byte then 1 else 8)) c.cpu := by
    have pc : (get_arch_pc ()).run c.cpu = .ok (atOffset l.actualEntry i) c.cpu := run_read _ _ _ c.pc
    simp [observe, run_bind, Quic.RISCV64.LinuxRAM.run_map, run_pure, pc, b.read _ c.complete,
      readAt, loadAddress]
    cases byte <;> rfl
  apply c.writeStep entry hi _ d _ decoded _ seen
  cases byte
  · have read := registerWordRead _ src unmasked status mode atStatus mp user translation ram align
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
    change (execute_LOAD a (.Regidx b.index) (.Regidx d.index) false 8).run stage = _
    simp only [execute_LOAD, run_bind, width]
    erw [read]
    have signed : ∀ data : Word, extend_value false data = data := by
      intro data
      simp [extend_value, sign_extend, Sail.BitVec.signExtend]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    rw [signed, run_bind, d.write, dst]
    rfl
  · have read := registerWidth1Read _ src unmasked status mode atStatus mp user translation ram align
    have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run stage = .ok () stage := rfl
    change (execute_LOAD a (.Regidx b.index) (.Regidx d.index) true 1).run stage = _
    simp only [execute_LOAD, run_bind, width]
    erw [read]
    change (wX_bits _ ((mappedBytes (view s stage) (b.get stage + sign_extend a) 1).zeroExtend 64)
      >>= fun _ => pure RETIRE_SUCCESS).run stage = _
    rw [run_bind, d.write, dst]
    rfl


private theorem byteStoreEffect (s : RAMMachine) (src dst : regidx) (word : Word) (t : RAMMachine)
    (read : (rX_bits src).run s = .ok word s)
    (written : (vmem_write dst 0 1 (word.truncate 8) (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 src dst 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, written]
  rfl


def Cursor.byteStage (c : Cursor l s i) (p : Word) (b : Byte)
    (safe : ¬ s.footprint p.toNat) : Cursor l s (i+4) :=
  c.advance (i+4) (patchRAM (c.stage 4) p b)
    (c.stageComplete 4) (resident_trans (c.stageFrame 4) (resident_patch _ _ _ _ safe))

def Cursor.wordStage (c : Cursor l s i) (p v : Word)
    (safe : ∀ j < 8, ¬ s.footprint (atOffset p j).toNat) : Cursor l s (i+4) :=
  c.advance (i+4) (patchWord (c.stage 4) p v)
    (by intro g; rw [patchRegs]; exact c.stageComplete 4 g)
    (resident_trans (c.stageFrame 4) (resident_patchWord _ _ _ _ safe))

theorem observedStore (c : Cursor l s i) (src dst : G) (width : Nat) :
    (observe (.STORE (0, .Regidx src.index, .Regidx dst.index, width))).run c.cpu =
      .ok (writeAt l.actualEntry i (dst.get c.cpu) width) c.cpu := by
  have pc : (get_arch_pc ()).run c.cpu = .ok (atOffset l.actualEntry i) c.cpu := run_read _ _ _ c.pc
  simp [observe, run_bind, Quic.RISCV64.LinuxRAM.run_map, run_pure, pc, dst.read _ c.complete, writeAt]
  rfl

theorem Cursor.storeByte (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (src dst : G) (p : Word) (safe : ¬ s.footprint p.toNat)
    (loan : OrdinaryByteWrite (c.stage 4) (dst.get c.cpu) p)
    (decoded : decodedAt i = .STORE (0, .Regidx src.index, .Regidx dst.index, 1)) :
    Segment (continuation l) c.cpu [writeAt l.actualEntry i (dst.get c.cpu) 1]
      (c.byteStage p ((src.get c.cpu).truncate 8) safe).cpu := by
  let stage := c.stage 4
  have srcRead : (rX_bits (.Regidx src.index)).run stage = .ok (src.get c.cpu) stage := by
    have h := src.read stage (c.stageComplete 4)
    rw [show src.get stage = src.get c.cpu from src.getNextPC _ _] at h
    exact h
  have dstRead : (rX_bits (.Regidx dst.index)).run stage = .ok (dst.get c.cpu) stage := by
    have h := dst.read stage (c.stageComplete 4)
    rw [show dst.get stage = dst.get c.cpu from dst.getNextPC _ _] at h
    exact h
  have write := registerByteWrite (.Regidx dst.index) (off := (0 : Word)) (physical := p) dstRead
    (by change OrdinaryByteWrite (c.stage 4) (dst.get c.cpu + 0#64) p; rw [BitVec.add_zero]; exact loan) ((src.get c.cpu).truncate 8)
  have effect := byteStoreEffect stage (.Regidx src.index) (.Regidx dst.index) _ _ srcRead write
  exact stepOne entry c.frame i hi c.pc _ decoded (observedStore c src dst _) effect (read_put _ _ _) rfl

private theorem wordShell (m : RAMMachine) (p v : Word) : Shell m (patchWord m p v) := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing m with
  | nil => rfl
  | cons j js ih => exact (show Shell m (patchRAM m _ _) from rfl).trans (ih _)

theorem Cursor.storeWord (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (src dst : G) (p : Word) (safe : ∀ j < 8, ¬ s.footprint (atOffset p j).toNat)
    (loan : OrdinaryWordWrite (c.stage 4) (dst.get c.cpu) p)
    (aligned : (dst.get c.cpu).toNat % 8 = 0)
    (decoded : decodedAt i = .STORE (0, .Regidx src.index, .Regidx dst.index, 8)) :
    Segment (continuation l) c.cpu [writeAt l.actualEntry i (dst.get c.cpu) 8]
      (c.wordStage p (src.get c.cpu) safe).cpu := by
  let stage := c.stage 4
  have srcRead : (rX_bits (.Regidx src.index)).run stage = .ok (src.get c.cpu) stage := by
    have h := src.read stage (c.stageComplete 4)
    rw [show src.get stage = src.get c.cpu from src.getNextPC _ _] at h
    exact h
  have dstRead : (rX_bits (.Regidx dst.index)).run stage = .ok (dst.get c.cpu) stage := by
    have h := dst.read stage (c.stageComplete 4)
    rw [show dst.get stage = dst.get c.cpu from dst.getNextPC _ _] at h
    exact h
  have effect := storeMapped stage (.Regidx src.index) (.Regidx dst.index) 0 (dst.get c.cpu) p
    (src.get c.cpu) dstRead srcRead
    (by change OrdinaryWordWrite (c.stage 4) (dst.get c.cpu + 0#64) p; rw [BitVec.add_zero]; exact loan)
    (by change (dst.get c.cpu + 0#64).toNat % 8 = 0; rw [BitVec.add_zero]; exact aligned)
  refine stepOne entry c.frame i hi c.pc _ decoded (observedStore c src dst _) effect ?_ ?_
  · rw [patchRegs]
    exact read_put _ _ _
  · exact (show Shell c.cpu stage from rfl).trans (wordShell stage p (src.get c.cpu))

@[simp] theorem Cursor.getByte (c : Cursor l s i) (g : G) (p : Word) (b : Byte) (safe : _) :
    g.get (c.byteStage p b safe).cpu = g.get c.cpu := by
  rw [show (c.byteStage p b safe).cpu = put (patchRAM (c.stage 4) p b) .PC _ from rfl, g.getPC]
  exact g.getNextPC _ _

@[simp] theorem Cursor.getWord (c : Cursor l s i) (g : G) (p v : Word) (safe : _) :
    g.get (c.wordStage p v safe).cpu = g.get c.cpu := by
  rw [show (c.wordStage p v safe).cpu = put (patchWord (c.stage 4) p v) .PC _ from rfl, g.getPC]
  have same : g.get (patchWord (c.stage 4) p v) = g.get (c.stage 4) := by
    unfold G.get
    rw [patchRegs]
  rw [same]
  exact g.getNextPC _ _

theorem byteMem (c : Cursor l s i) (p : Word) (b : Byte) (safe : _) :
    (c.byteStage p b safe).cpu.mem = (patchRAM c.cpu p b).mem := rfl

theorem wordMem (c : Cursor l s i) (p v : Word) (safe : _) :
    (c.wordStage p v safe).cpu.mem = (patchWord c.cpu p v).mem := by
  unfold Cursor.wordStage Cursor.advance
  change (patchWord (c.stage 4) p v).mem = _
  unfold patchWord
  generalize List.range 8 = bytes
  generalize RHS : c.stage 4 = st
  have same : st.mem = c.cpu.mem := by rw [← RHS]; rfl
  clear RHS
  generalize c.cpu = orig at same ⊢
  induction bytes generalizing st orig with
  | nil => exact same
  | cons i is ih => exact ih _ _ (by simp [patchRAM, same])

def liveWord (s : Guest) (m : RAMMachine) (p : Word) : Word := mappedBytes (view s m) p 8

theorem byteEqual (s : Guest) {m n : RAMMachine} (h : m.mem = n.mem) (a : Word) :
    liveByte s m a = liveByte s n a := by simp [liveByte, h]

theorem mappedBytes_eq {f g : LinuxMapping} (a : Baseline.Address) (n : Nat)
    (same : ∀ j < n, f.byteAt (atOffset a j) = g.byteAt (atOffset a j)) :
    mappedBytes f a n = mappedBytes g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simpa [mappedBytes, atOffset] using same 0 (by decide)
    | succ n =>
      simp only [mappedBytes]
      have lower : f.byteAt a = g.byteAt a := by simpa [atOffset] using same 0 (by omega)
      rw [lower, ih (a+1#64)]
      intro j hj
      have eq : atOffset (a+1#64) j = atOffset a (j+1) := by
        unfold atOffset
        rw [BitVec.ofNat_add]
        change a + 1 + BitVec.ofNat 64 j = a + (BitVec.ofNat 64 j + 1)
        bv_omega
      rw [eq]
      exact same (j+1) (by omega)

theorem mappedBytes_of_word (f : LinuxMapping) (a : Baseline.Address) (v : Word)
    (bytes : ∀ j < 8, f.byteAt (atOffset a j) = (v >>> (8 * j)).setWidth 8) :
    mappedBytes f a 8 = v := by
  have data (j : Nat) (h : j < 8) :
      f.byteAt (a + BitVec.ofNat 64 j) = v.extractLsb' (8*j) 8 := by
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
    exact bytes j h
  change mappedBytes f a 8 = v
  simp only [mappedBytes, BitVec.add_assoc]
  have a0 : f.byteAt a = v.extractLsb' 0 8 := by simpa using data 0 (by decide)
  have a1 : f.byteAt (a+1#64) = v.extractLsb' 8 8 := data 1 (by decide)
  have a2 : f.byteAt (a+2#64) = v.extractLsb' 16 8 := data 2 (by decide)
  have a3 : f.byteAt (a+3#64) = v.extractLsb' 24 8 := data 3 (by decide)
  have a4 : f.byteAt (a+4#64) = v.extractLsb' 32 8 := data 4 (by decide)
  have a5 : f.byteAt (a+5#64) = v.extractLsb' 40 8 := data 5 (by decide)
  have a6 : f.byteAt (a+6#64) = v.extractLsb' 48 8 := data 6 (by decide)
  have a7 : f.byteAt (a+7#64) = v.extractLsb' 56 8 := data 7 (by decide)
  simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide,
    show 1#64 + 3#64 = 4#64 by decide, show 1#64 + 4#64 = 5#64 by decide,
    show 1#64 + 5#64 = 6#64 by decide, show 1#64 + 6#64 = 7#64 by decide,
    a0, a1, a2, a3, a4, a5, a6, a7]
  bv_normalize

theorem liveWord_mem {s : Guest} {m n : RAMMachine} (h : m.mem = n.mem) (p : Baseline.Address) :
    liveWord s m p = liveWord s n p := by
  unfold liveWord
  apply mappedBytes_eq
  intro j hj
  change (m.mem[_]?).getD 0 = (n.mem[_]?).getD 0
  rw [h]

end Quic.TlsAppend.RISCV64
