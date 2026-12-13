import Proofs.QuicCertMessageRISCV64Memory

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def tailTrace (k : Public) : List Access :=
  [writeAt k.entry 148 (address (output k) (11 + k.count)) 1,
   writeAt k.entry 152 (address (output k) (12 + k.count)) 1,
   writeAt k.entry 156 k.written 8, event k.entry 160, event k.entry 164]

def failureTrace (k : Public) : List Access :=
  if expectedStatus k = 1 then [event k.entry 168, event k.entry 172]
  else [event k.entry 176, event k.entry 180]

structure Terminal (l : Load .linuxRV) (s : Guest) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (continuation l)
  next : t.regs.get? .nextPC = some (continuation l)
  status : t.regs.get? .x10 = some (BitVec.ofNat 64 (expectedStatus (key l s)))
  frame : MachineFrame s t

theorem finishSuccess {l s} (h : Loaded l s) {t : RAMMachine}
    (ok : successful (key l s)) (copied : CopyState l s t (key l s).count) :
    ∃ u, Executes (tailTrace (key l s)) t u ∧ Terminal l s u ∧
      u.mem = (tailMemory s (key l s) t).mem := by
  let k := key l s
  let b := l.actualEntry
  let d := output k
  let i := 11 + k.count
  let j := 12 + k.count
  let dst := address d i
  let total := BitVec.ofNat 64 (size k)
  have at148 : t.regs.get? .PC = some (address b 148) := by simpa using copied.pc
  have a0 : dst + sign_extend (m := 64) (0#12) = address d i := by simp [dst]; rfl
  have a1 : dst + sign_extend (m := 64) (1#12) = address d j := by
    change address d i + 1#64 = address d j
    rw [addOne, show i+1=j by dsimp [i,j]; omega]
  have wi : i < size k := by unfold i size messageSize; omega
  have wj : j < size k := by unfold j size messageSize; omega
  let a := byteStore s t dst 0 (address b 152)
  have e148 : Executes [writeAt b 148 dst 1] t a :=
    stepStoreByte h StoreAt.extensionsHigh ok wi copied.frame.1 at148 dst 0
      copied.destination (runZero _) a0
  have f152 := copied.frame.storeByte h _ (outputWritable h ok i wi) 0 (address b 152)
  let c := byteStore s a (address d j) 0 (address b 156)
  have e152 : Executes [writeAt b 152 (address d j) 1] a c := by
    have ptr : a.regs.get? .x12 = some dst := by
      simp [a, byteStore_regs, setPCs, read_put_other, copied.destination, dst, i, d, k]
    exact stepStoreByte h StoreAt.extensionsLow ok wj f152.1 (atSetPCs _ _) dst 0 ptr (runZero _) a1
  have f156 := f152.storeByte h _ (outputWritable h ok j wj) 0 (address b 156)
  let w := wordStore s c k.written total (address b 160)
  have e156 : Executes [writeAt b 156 k.written 8] c w := by
    apply stepStoreWord h total f156.1 (atSetPCs _ _)
    · simp [c, a, byteStore_regs, setPCs, read_put_other, copied.written]
    · simp [c, a, byteStore_regs, setPCs, read_put_other, copied.total, total, k]
  have f160 := f156.storeWord h total (address b 160)
  let q := advance w .x10 0 (address b 164)
  have e160 : Executes [event b 160] w q :=
    stepAdd h AddAt.success rfl f160.1 (atSetPCs _ _) 0 (runZero _ _)
  have f164 := f160.advance .x10 0 (address b 164) (by simp [ScratchRegister])
  let u := setPCs q (continuation l)
  have e164 : Executes [event b 164] q u := stepReturn h .success f164.1 (atAdvance _ _ _ _)
  refine ⟨u, ((((e148.append e152).append e156).append e160).append e164), ?_, rfl⟩
  refine ⟨atSetPCs _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    ?_, f164.pcs _⟩
  change u.regs.get? .x10 = some (BitVec.ofNat 64 (expectedStatus k))
  have success : expectedStatus k = 0 := ok
  simp [u, q, advance, setPCs, read_put, read_put_other, success]

theorem finishFailure {l s} (h : Loaded l s) {t : RAMMachine}
    (bad : ¬ successful (key l s)) (v : ValidationResult l s t) :
    ∃ u, Executes (failureTrace (key l s)) t u ∧ Terminal l s u ∧ u.mem = t.mem := by
  let k := key l s
  let b := l.actualEntry
  have codes : expectedStatus k = 1 ∨ expectedStatus k = 2 :=
    (expectedStatus_cases k).resolve_left bad
  rcases codes with short | malformed
  · let q := advance t .x10 1 (address b 172)
    have pc : t.regs.get? .PC = some (address b 168) := by
      have e := v.pc
      change t.regs.get? .PC = some (address b (validatedSite k)) at e
      simpa [validatedSite, short] using e
    have e168 : Executes [event b 168] t q :=
      stepAdd h AddAt.short rfl v.frame.1 pc 0 (runZero _ _)
    have fq := v.frame.advance .x10 1 (address b 172) (by simp [ScratchRegister])
    let u := setPCs q (continuation l)
    have e172 : Executes [event b 172] q u := stepReturn h .short fq.1 (atAdvance _ _ _ _)
    refine ⟨u, ?_, ⟨atSetPCs _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
      ?_, fq.pcs _⟩, rfl⟩
    · change Executes (failureTrace k) t u
      simpa [failureTrace, short] using e168.append e172
    · change u.regs.get? .x10 = some (BitVec.ofNat 64 (expectedStatus k))
      simp [u, q, advance, setPCs, read_put, read_put_other, short]
  · let q := advance t .x10 2 (address b 180)
    have pc : t.regs.get? .PC = some (address b 176) := by
      have e := v.pc
      change t.regs.get? .PC = some (address b (validatedSite k)) at e
      simpa [validatedSite, malformed] using e
    have e176 : Executes [event b 176] t q :=
      stepAdd h AddAt.malformed rfl v.frame.1 pc 0 (runZero _ _)
    have fq := v.frame.advance .x10 2 (address b 180) (by simp [ScratchRegister])
    let u := setPCs q (continuation l)
    have e180 : Executes [event b 180] q u := stepReturn h .malformed fq.1 (atAdvance _ _ _ _)
    refine ⟨u, ?_, ⟨atSetPCs _ _, (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
      ?_, fq.pcs _⟩, rfl⟩
    · change Executes (failureTrace k) t u
      simpa [failureTrace, malformed] using e176.append e180
    · change u.regs.get? .x10 = some (BitVec.ofNat 64 (expectedStatus k))
      simp [u, q, advance, setPCs, read_put, read_put_other, malformed]

end Quic.CertMessage.RISCV64
