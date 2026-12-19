import Proofs.QuicTlsAppendARM64Loop
import Proofs.QuicStreamAdvanceARM64Memory
import Expected.QuicTPIntARM64Path

namespace Quic.TPWrite.ARM64.Access

open Arm64
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.SetLossTimer.RFC9002 (Prefix)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev Retained := MemoryFrame (fun _ => True)

variable {m t : Memory}

theorem keep (m : Memory) : Retained m m := MemoryFrame.refl _ _

theorem store8 {a v} (h : Retained m t) : Retained m (t.write8 a v) :=
  h.trans ⟨fun _ no => (no trivial).elim,fun _ => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,
    fun _ _ => TlsAppend.ARM64.readPermPreserved _ _ _ _ _⟩

theorem store16 {a v} (h : Retained m t) : Retained m (t.write16 a v) := by
  unfold Memory.write16
  repeat first | exact h | apply store8

theorem store32 {a v} (h : Retained m t) : Retained m (t.write32 a v) := by
  unfold Memory.write32
  repeat first | exact h | apply store8

theorem store64 {a v} (h : Retained m t) : Retained m (t.write64 a v) := by
  unfold Memory.write64
  repeat first | exact h | apply store8

theorem store128 {a v} (h : Retained m t) : Retained m (t.write128 a v) := by
  unfold Memory.write128
  repeat first | exact h | apply store64


theorem store {a v w} (h : Retained m t) : Retained m (t.writeSized w a v) := by
  cases w <;> first | exact store8 h | exact store16 h | exact store32 h | exact store64 h

theorem vector {a v w} (h : Retained m t) : Retained m (t.writeSimdSized w a v) := by
  cases w <;> first | exact store8 h | exact store16 h | exact store32 h | exact store64 h | exact store128 h

theorem vectors {w rd n vt ea} (h : Retained m t) :
    Retained m (simdStoreRegs w rd n vt ea t) := by
  induction n generalizing t vt ea with
  | zero => exact h
  | succ n ih => exact ih (vector h)

theorem loadRegs (w mem n vt ea s) : (simdLoadRegs w mem n vt ea s).mem = s.mem := by
  induction n generalizing vt ea s with
  | zero => rfl
  | succ n ih => rw [simdLoadRegs,ih]; rfl

theorem svc (s : State) : (evalSvc noSyscalls s).mem = s.mem := by
  change Memory.mk (fun a => if (s.mem.perm a).frozen then s.mem.cells a else s.mem.cells a) = s.mem
  simp

theorem choice (p : Prop) [Decidable p] (s t : State) :
    (if p then s else t).mem = if p then s.mem else t.mem := by split <;> rfl

theorem branch {p : Prop} [Decidable p] {v : Memory} (yes : Retained m t) (no : Retained m v) :
    Retained m (if p then t else v) := by split <;> assumption

theorem simd (s rd r) : (applySimdResult s rd r).mem = s.mem := by
  cases r <;> rfl

theorem sat (s rd r f) : (applySimdSatResult s rd r f).mem = s.mem := by
  cases r <;> cases f <;> rfl

theorem mem_writeReg (s a b c) : (State.writeReg s a b c).mem = s.mem := rfl
theorem mem_writeReg64 (s a b) : (State.writeReg64 s a b).mem = s.mem := rfl
theorem mem_writeReg32 (s a b) : (State.writeReg32 s a b).mem = s.mem := rfl
theorem mem_writeVReg128 (s a b) : (State.writeVReg128 s a b).mem = s.mem := rfl
theorem mem_writeVReg32 (s a b) : (State.writeVReg32 s a b).mem = s.mem := rfl
theorem mem_writeVReg64 (s a b) : (State.writeVReg64 s a b).mem = s.mem := rfl
theorem mem_setStatus (s a) : (State.setStatus s a).mem = s.mem := rfl
theorem mem_setMem (s a) : (State.setMem s a).mem = a := rfl
theorem mem_setFpsr (s a) : (State.setFpsr s a).mem = s.mem := rfl
theorem mem_setPState (s a) : (State.setPState s a).mem = s.mem := rfl
theorem mem_setPC (s a) : (State.setPC s a).mem = s.mem := rfl
theorem mem_advancePC (s) : (State.advancePC s).mem = s.mem := rfl
theorem mem_stepExclOracle (s) : (State.stepExclOracle s).mem = s.mem := rfl

set_option linter.unusedSimpArgs false

macro "retainAccess" : tactic => `(tactic|
  (simp only [execInstWithSvc,execAddSubCarry,execAddSubExt,execAddSubImm,execAddSubShift,
     execBitfield,execCondCompare,execCondSelect,execDataProc1,execDataProc2,execDataProc3,
     execLdp,execLdr,execLdrLit,execLogicalImm,execLogicalShift,execMoveWide,execStp,execStr]
   repeat' first
    | exact keep _
    | apply store
    | apply vector
    | apply vectors
    | apply store8
    | apply store16
    | apply store32
    | apply store64
    | simp only [choice,
        loadRegs,
        svc,
        simd,
        sat,
        mem_writeReg,
        mem_writeReg64,
        mem_writeReg32,
        mem_writeVReg128,
        mem_writeVReg32,
        mem_writeVReg64,
        mem_setStatus,
        mem_setMem,
        mem_setFpsr,
        mem_setPState,
        mem_setPC,
        mem_advancePC,
        mem_stepExclOracle]
    | apply branch
    | split))

private theorem retain_adr (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.adr v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_addSubImm (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.addSubImm v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_logicalImm (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.logicalImm v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_moveWide (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.moveWide v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_bitfield (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.bitfield v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_extr (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.extr v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_b (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.b v0) s).mem := by
  retainAccess

private theorem retain_bl (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.bl v0) s).mem := by
  retainAccess

private theorem retain_bCond (s : State) (v0 v1) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.bCond v0 v1) s).mem := by
  retainAccess

private theorem retain_cbz (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cbz v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_tbz (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.tbz v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_br (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.br v0) s).mem := by
  retainAccess

private theorem retain_blr (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.blr v0) s).mem := by
  retainAccess

private theorem retain_ret (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ret v0) s).mem := by
  retainAccess

private theorem retain_nop (s : State) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.nop) s).mem := by
  retainAccess

private theorem retain_hint (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.hint v0) s).mem := by
  retainAccess

private theorem retain_barrier (s : State) (v0 v1) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.barrier v0 v1) s).mem := by
  retainAccess

private theorem retain_sysReg (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.sysReg v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_dcZva (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.dcZva v0) s).mem := by
  retainAccess

private theorem retain_system (s : State) (v0 v1) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.system v0 v1) s).mem := by
  retainAccess

private theorem retain_udf (s : State) (v0) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.udf v0) s).mem := by
  retainAccess

private theorem retain_logicalShift (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.logicalShift v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_addSubShift (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.addSubShift v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_addSubExt (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.addSubExt v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_addSubCarry (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.addSubCarry v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_condCompareReg (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.condCompareReg v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_condCompareImm (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.condCompareImm v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_condSelect (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.condSelect v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_dataProc1 (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.dataProc1 v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_dataProc2 (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.dataProc2 v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_dataProc3 (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.dataProc3 v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_crc32 (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.crc32 v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_ldr (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldr v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_ldrLit (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldrLit v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_str (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.str v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_ldp (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldp v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_stp (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.stp v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_ldnp (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldnp v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_stnp (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.stnp v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_ldarStlr (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldarStlr v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_ldxr (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldxr v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_stxr (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.stxr v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_ldxp (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldxp v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_stxp (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.stxp v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_cas (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cas v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_casp (s : State) (v0 v1 v2 v3 v4 v5 v6 v7) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.casp v0 v1 v2 v3 v4 v5 v6 v7) s).mem := by
  retainAccess

private theorem retain_atomicRmw (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.atomicRmw v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_ldapr (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldapr v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_ldapurStlur (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldapurStlur v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_prfm (s : State) (v0 v1) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.prfm v0 v1) s).mem := by
  retainAccess

private theorem retain_prfmLit (s : State) (v0 v1) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.prfmLit v0 v1) s).mem := by
  retainAccess

private theorem retain_ldrSimd (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldrSimd v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_strSimd (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.strSimd v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_ldrSimdLit (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldrSimdLit v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_ldpSimd (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldpSimd v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_stpSimd (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.stpSimd v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_ldnpSimd (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.ldnpSimd v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_stnpSimd (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.stnpSimd v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_st1SinglePost (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.st1SinglePost v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_simdLdSt1Single (s : State) (v0 v1 v2 v3 v4 v5 v6 v7 v8) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdLdSt1Single v0 v1 v2 v3 v4 v5 v6 v7 v8) s).mem := by
  retainAccess

private theorem retain_simdLdSt1Multi (s : State) (v0 v1 v2 v3 v4 v5 v6 v7) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdLdSt1Multi v0 v1 v2 v3 v4 v5 v6 v7) s).mem := by
  retainAccess

private theorem retain_simdLdStMulti (s : State) (v0 v1 v2 v3 v4 v5 v6 v7) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdLdStMulti v0 v1 v2 v3 v4 v5 v6 v7) s).mem := by
  retainAccess

private theorem retain_simdLd1r (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdLd1r v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_fmovGprVec (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fmovGprVec v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_fpDataProc1 (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpDataProc1 v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_fpDataProc2 (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpDataProc2 v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_fpCompare (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpCompare v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_fpImm (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpImm v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_fpCondCompare (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpCondCompare v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_fpCondSelect (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpCondSelect v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_fpDataProc3 (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpDataProc3 v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_fpFixedConv (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.fpFixedConv v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_simdImmShift (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdImmShift v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_simdInsDup (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdInsDup v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_simdThreeSame (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdThreeSame v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_simdTwoRegMisc (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdTwoRegMisc v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_simdAcrossLanes (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdAcrossLanes v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_simdPermute (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdPermute v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_simdExt (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdExt v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_simdTbl (s : State) (v0 v1 v2 v3 v4 v5) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdTbl v0 v1 v2 v3 v4 v5) s).mem := by
  retainAccess

private theorem retain_simdAddpScalar (s : State) (v0 v1) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdAddpScalar v0 v1) s).mem := by
  retainAccess

private theorem retain_simdDupScalar (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdDupScalar v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_simdPmull (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdPmull v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_simdThreeDiff (s : State) (v0 v1 v2 v3 v4 v5 v6) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.simdThreeDiff v0 v1 v2 v3 v4 v5 v6) s).mem := by
  retainAccess

private theorem retain_aes (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.aes v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_cryptoSha2Reg (s : State) (v0 v1 v2) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cryptoSha2Reg v0 v1 v2) s).mem := by
  retainAccess

private theorem retain_cryptoSha3Reg (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cryptoSha3Reg v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_cryptoSha512Reg2 (s : State) (v0 v1) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cryptoSha512Reg2 v0 v1) s).mem := by
  retainAccess

private theorem retain_cryptoSha512Reg3 (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cryptoSha512Reg3 v0 v1 v2 v3) s).mem := by
  retainAccess

private theorem retain_cryptoSha3FourReg (s : State) (v0 v1 v2 v3 v4) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cryptoSha3FourReg v0 v1 v2 v3 v4) s).mem := by
  retainAccess

private theorem retain_cryptoXar (s : State) (v0 v1 v2 v3) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) (.cryptoXar v0 v1 v2 v3) s).mem := by
  retainAccess

theorem instruction (s : State) (i : Instr) :
    Retained s.mem (execInstWithSvc (evalSvc noSyscalls) i s).mem := by
  cases i
  · apply retain_adr
  · apply retain_addSubImm
  · apply retain_logicalImm
  · apply retain_moveWide
  · apply retain_bitfield
  · apply retain_extr
  · apply retain_b
  · apply retain_bl
  · apply retain_bCond
  · apply retain_cbz
  · apply retain_tbz
  · apply retain_br
  · apply retain_blr
  · apply retain_ret
  · apply retain_nop
  · apply retain_hint
  · apply retain_barrier
  · apply retain_sysReg
  · apply retain_dcZva
  · apply retain_system
  · apply retain_udf
  · apply retain_logicalShift
  · apply retain_addSubShift
  · apply retain_addSubExt
  · apply retain_addSubCarry
  · apply retain_condCompareReg
  · apply retain_condCompareImm
  · apply retain_condSelect
  · apply retain_dataProc1
  · apply retain_dataProc2
  · apply retain_dataProc3
  · apply retain_crc32
  · apply retain_ldr
  · apply retain_ldrLit
  · apply retain_str
  · apply retain_ldp
  · apply retain_stp
  · apply retain_ldnp
  · apply retain_stnp
  · apply retain_ldarStlr
  · apply retain_ldxr
  · apply retain_stxr
  · apply retain_ldxp
  · apply retain_stxp
  · apply retain_cas
  · apply retain_casp
  · apply retain_atomicRmw
  · apply retain_ldapr
  · apply retain_ldapurStlur
  · apply retain_prfm
  · apply retain_prfmLit
  · apply retain_ldrSimd
  · apply retain_strSimd
  · apply retain_ldrSimdLit
  · apply retain_ldpSimd
  · apply retain_stpSimd
  · apply retain_ldnpSimd
  · apply retain_stnpSimd
  · apply retain_st1SinglePost
  · apply retain_simdLdSt1Single
  · apply retain_simdLdSt1Multi
  · apply retain_simdLdStMulti
  · apply retain_simdLd1r
  · apply retain_fmovGprVec
  · apply retain_fpDataProc1
  · apply retain_fpDataProc2
  · apply retain_fpCompare
  · apply retain_fpImm
  · apply retain_fpCondCompare
  · apply retain_fpCondSelect
  · apply retain_fpDataProc3
  · apply retain_fpFixedConv
  · apply retain_simdImmShift
  · apply retain_simdInsDup
  · apply retain_simdThreeSame
  · apply retain_simdTwoRegMisc
  · apply retain_simdAcrossLanes
  · apply retain_simdPermute
  · apply retain_simdExt
  · apply retain_simdTbl
  · apply retain_simdAddpScalar
  · apply retain_simdDupScalar
  · apply retain_simdPmull
  · apply retain_simdThreeDiff
  · apply retain_aes
  · apply retain_cryptoSha2Reg
  · apply retain_cryptoSha3Reg
  · apply retain_cryptoSha512Reg2
  · apply retain_cryptoSha512Reg3
  · apply retain_cryptoSha3FourReg
  · apply retain_cryptoXar

theorem path {s t : State} {stop : State → Prop}
    (run : Prefix TPInt.ARM64.advance stop s t) : Retained s.mem t.mem := by
  induction run with
  | done => exact keep _
  | @next a b c _ step _ tail =>
    refine MemoryFrame.trans ?_ tail
    unfold TPInt.ARM64.advance at step
    cases hu : (Program.ofWords 0 [] [] noSyscalls).fetchMem a.mem a.pc with
    | none => rw [hu] at step; cases step
    | some i =>
      rw [hu] at step
      cases step
      exact instruction a i

end Quic.TPWrite.ARM64.Access
