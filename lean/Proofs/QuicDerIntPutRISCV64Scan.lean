import Proofs.RISCV64ResidentWord
import Proofs.QuicDerIntPutRISCV64Steps
import Proofs.QuicDerIntPutBaseline

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def MachineFrame (s : Guest) (t : RAMMachine) : Prop :=
  ResidentFrame s.footprint s.machine t ∧
    {t with regs := s.machine.regs, mem := s.machine.mem} = s.machine

theorem MachineFrame.refl (s : Guest) : MachineFrame s s.machine :=
  ⟨resident_refl _ _, rfl⟩

theorem MachineFrame.advance {s : Guest} {t : RAMMachine} (f : MachineFrame s t)
    (reg : Register) (v : RegisterType reg) (a : Address) (scratch : ScratchRegister reg) :
    MachineFrame s (advance t reg v a) :=
  ⟨resident_trans f.1 (frameAdvance _ _ _ _ _ scratch), f.2⟩

theorem MachineFrame.pcs {s : Guest} {t : RAMMachine} (f : MachineFrame s t) (a : Address) :
    MachineFrame s (setPCs t a) :=
  ⟨resident_trans f.1 (frameSetPCs _ _ _), f.2⟩

theorem sourceBound (l : Load .linuxRV) (s : Guest) : (key l s).skip < 32 :=
  (reference_split (length_slice _ _ 32)).1

theorem startReg {l s} (h : Loaded l s) (r : Register)
    (hr : r ∈ [.x2,.x10,.x11,.x12,.x13,.x14,.x15,.x16]) [Inhabited (RegisterType r)] :
    s.machine.regs.get? r = some (reg s.machine r) := by
  have hs := h.registers r hr
  cases e : s.machine.regs.get? r <;> simp [reg, e] at hs ⊢

theorem addOne (p : Address) (i : Nat) : address p i + 1#64 = address p (i+1) := address_next p i

theorem subSmall (n : Nat) (hn : 0 < n) (hb : n ≤ 32) :
    BitVec.ofNat 64 n + (-1#64) = BitVec.ofNat 64 (n - 1) := by
  have eq : BitVec.ofNat 64 n + (-1#64) = BitVec.ofNat 64 n - 1#64 := by bv_omega
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt (by omega : n - 1 < 2^64)]
  omega

theorem natWordEq (a b : Nat) (ha : a ≤ 32) (hb : b ≤ 32) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj]
  simp [Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega : b < 2^64)]

theorem runZero (t : RAMMachine) (pc : Address) :
    (rX_bits (r 0)).run (put t .nextPC pc) = .ok 0#64 (put t .nextPC pc) := rfl

theorem runX10 {t : RAMMachine} {v : Address} (h : t.regs.get? .x10 = some v) (pc : Address) :
    (rX_bits (r 10)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x10 _ (inStage t _ _ _ (by decide) h)]

theorem runX11 {t : RAMMachine} {v : Address} (h : t.regs.get? .x11 = some v) (pc : Address) :
    (rX_bits (r 11)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x11 _ (inStage t _ _ _ (by decide) h)]

theorem runX13 {t : RAMMachine} {v : Address} (h : t.regs.get? .x13 = some v) (pc : Address) :
    (rX_bits (r 13)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x13 _ (inStage t _ _ _ (by decide) h)]

theorem runX14 {t : RAMMachine} {v : Address} (h : t.regs.get? .x14 = some v) (pc : Address) :
    (rX_bits (r 14)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x14 _ (inStage t _ _ _ (by decide) h)]

theorem runX15 {t : RAMMachine} {v : Address} (h : t.regs.get? .x15 = some v) (pc : Address) :
    (rX_bits (r 15)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x15 _ (inStage t _ _ _ (by decide) h)]

theorem runX16 {t : RAMMachine} {v : Address} (h : t.regs.get? .x16 = some v) (pc : Address) :
    (rX_bits (r 16)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x16 _ (inStage t _ _ _ (by decide) h)]


structure ScanState (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (i : Nat) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry 6)
  source : t.regs.get? .x10 = some (address (key l s).src i)
  count : t.regs.get? .x13 = some (BitVec.ofNat 64 (32 - i))
  destination : t.regs.get? .x11 = some (key l s).dst
  written : t.regs.get? .x12 = some (key l s).written
  one : t.regs.get? .x16 = some 1#64
  mem : t.mem = s.machine.mem
  frame : MachineFrame s t

structure HeaderState (l : Load .linuxRV) (s : Guest) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry 22)
  source : t.regs.get? .x10 = some (address (key l s).src (key l s).skip)
  count : t.regs.get? .x13 = some (BitVec.ofNat 64 (32 - (key l s).skip))
  byte : t.regs.get? .x14 = some ((liveByte s s.machine (address (key l s).src (key l s).skip)).setWidth 64)
  destination : t.regs.get? .x11 = some (key l s).dst
  written : t.regs.get? .x12 = some (key l s).written
  mem : t.mem = s.machine.mem
  frame : MachineFrame s t

theorem scanStart {l s} (h : Loaded l s) :
    ∃ t, Executes (Quic.DerIntPut.sites l.actualEntry [0,4]) s.machine t ∧ ScanState l s t 0 := by
  let b := l.actualEntry
  let u := advance s.machine .x13 32#64 (address b 4)
  let v := advance u .x16 1#64 (address b 6)
  have f := MachineFrame.refl s
  have run0 : Executes [event b 0] s.machine u := by
    have hp : s.machine.regs.get? .PC = some (address b 0) := by simpa [address_zero] using h.atPC
    simpa [u] using stepAdd h AddAt.init rfl f.1 hp 0#64 (runZero _ _)
  have fu : MachineFrame s u := f.advance _ _ _ (by simp [ScratchRegister])
  have run4 : Executes [event b 4] u v := by
    simpa [v] using stepAdd h AddAt.one rfl fu.1 (atAdvance _ _ _ _) 0#64 (runZero _ _)
  refine ⟨v, run0.append run4, ?_⟩
  have src := startReg h .x10 (by decide)
  have dst := startReg h .x11 (by decide)
  have len := startReg h .x12 (by decide)
  change s.machine.regs.get? .x10 = some (key l s).src at src
  change s.machine.regs.get? .x11 = some (key l s).dst at dst
  change s.machine.regs.get? .x12 = some (key l s).written at len
  exact ⟨atAdvance _ _ _ _, by simp [v,u,address_zero,advance,read_put_other,src],
    by simp [v,u,advance,read_put,read_put_other],
    by simp [v,u,advance,read_put_other,dst], by simp [v,u,advance,read_put_other,len],
    by simp [v,advance,read_put,read_put_other], rfl,
    fu.advance _ _ _ (by simp [ScratchRegister])⟩

def trimStepTrace (p : Public) (i : Nat) : List Access :=
  readAt p.entry 6 (address p.src i) 1 :: Quic.DerIntPut.sites p.entry [10,14,16,18,20]

theorem scanTrim {l s} (h : Loaded l s) (i : Nat) (hi : i < 31) {t : RAMMachine}
    (st : ScanState l s t i) (hz : liveByte s s.machine (address (key l s).src i) = 0#8) :
    ∃ u, Executes (trimStepTrace (key l s) i) t u ∧ ScanState l s u (i+1) := by
  let b := l.actualEntry
  let a := address (key l s).src i
  let n := BitVec.ofNat 64 (32 - i)
  let y := advance t .x14 0#64 (address b 10)
  have byte : liveByte s t a = 0#8 := by simpa [a, liveByte, st.mem] using hz
  have rd : Executes [readAt b 6 a 1] t y := by
    simpa [a, b, y, byte] using stepLoad h (j := i) (i := 6) (by omega)
      (Or.inl rfl) st.frame.1 st.pc st.source
  have fy : MachineFrame s y := st.frame.advance _ _ _ (by simp [ScratchRegister])
  let z := setPCs y (address b 14)
  have yn : y.regs.get? .x13 = some n := by simp [y,advance,read_put_other,st.count] <;> rfl
  have yo : y.regs.get? .x16 = some 1#64 := by simp [y,advance,read_put_other,st.one]
  have notLast : n ≠ 1#64 := by
    change BitVec.ofNat 64 (32 - i) ≠ BitVec.ofNat 64 1
    exact fun e => by have q := (natWordEq (32 - i) 1 (by omega) (by decide)).mp e; omega
  have chk : Executes [event b 10] y z := by
    have term := stepBranch h BranchAt.last fy.1 (atAdvance _ _ _ _) n 1#64 (runX13 yn) (runX16 yo)
    simpa [branchTest, notLast, z, b] using term
  have fz := fy.pcs (address b 14)
  let w := setPCs z (address b 16)
  have zz : z.regs.get? .x14 = some 0#64 := by simp [z,y,advance,setPCs,read_put,read_put_other]
  have skip : Executes [event b 14] z w := by
    have term := stepBranch h BranchAt.nonzero fz.1 (atSetPCs _ _) 0#64 0#64 (runX14 zz) (runZero _)
    simpa [branchTest, w, b] using term
  have fw := fz.pcs (address b 16)
  have wp : w.regs.get? .x10 = some a := by
    simp [w,z,y,advance,setPCs,read_put_other,st.source,a]
  have wc : w.regs.get? .x13 = some n := by
    simp [w,z,setPCs,read_put_other,yn]
  let ap := advance w .x10 (a + 1#64) (address b 18)
  have ptrStep : Executes [event b 16] w ap := by
    simpa [ap,b] using stepAdd h AddAt.trimPtr rfl fw.1 (atSetPCs _ _) a (runX10 wp _)
  have fp := fw.advance .x10 (a + 1#64) (address b 18) (by simp [ScratchRegister])
  have apc : ap.regs.get? .x13 = some n := by simp [ap,advance,read_put_other,wc]
  let ac := advance ap .x13 (n + (-1#64)) (address b 20)
  have countStep : Executes [event b 18] ap ac := by
    simpa [ac,b] using stepAdd h AddAt.trimCnt rfl fp.1 (atAdvance _ _ _ _) n (runX13 apc _)
  have fc := fp.advance .x13 (n + (-1#64)) (address b 20) (by simp [ScratchRegister])
  let u := setPCs ac (address b 6)
  have again : Executes [event b 20] ac u := stepJump h fc.1 (atAdvance _ _ _ _)
  refine ⟨u, ((((rd.append chk).append skip).append ptrStep).append countStep).append again, ?_⟩
  have countValue : n + (-1#64) = BitVec.ofNat 64 (32 - (i+1)) := by
    dsimp only [n]
    rw [subSmall (32 - i) (by omega) (by omega), show 32 - i - 1 = 32 - (i+1) by omega]
  refine ⟨atSetPCs _ _, ?_, ?_, ?_, ?_, ?_, st.mem, fc.pcs _⟩
  · simp [u,ac,ap,advance,setPCs,read_put_other,read_put,a,addOne]
  · simp [u,ac,advance,setPCs,read_put_other,read_put]
    simpa using countValue
  · simp [u,ac,ap,w,z,y,advance,setPCs,read_put_other,st.destination]
  · simp [u,ac,ap,w,z,y,advance,setPCs,read_put_other,st.written]
  · simp [u,ac,ap,w,z,setPCs,advance,read_put_other,yo]

def trimTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (trimStepTrace p)

theorem scanPrefix {l s} (h : Loaded l s) {t : RAMMachine} (st : ScanState l s t 0)
    (n : Nat) (hn : n ≤ (key l s).skip) :
    ∃ u, Executes (trimTrace (key l s) n) t u ∧ ScanState l s u n := by
  have hk := sourceBound l s
  induction n with
  | zero => exact ⟨t, .stop t, st⟩
  | succ n ih =>
    obtain ⟨u, ran, step⟩ := ih (by omega)
    let input := slice (liveByte s s.machine) (key l s).src 32
    have hIndex : n < input.length := by simp [input, length_slice]; omega
    have hByte := scan_zero (xs := input) n (show n < (key l s).skip by omega)
    have zero : liveByte s s.machine (address (key l s).src n) = 0#8 := by
      have value : (slice (liveByte s s.machine) (key l s).src 32)[n]?.getD 0 = 0 := hByte
      rw [List.getElem?_eq_getElem hIndex, Option.getD_some,
        slice_get _ _ _ _ (show n < 32 by omega)] at value
      exact congrArg UInt8.toBitVec value
    obtain ⟨v, iter, tail⟩ := scanTrim h n (by omega) step zero
    refine ⟨v, ?_, tail⟩
    rw [trimTrace,List.range_succ,List.flatMap_append]
    exact ran.append iter


def scanExitTrace (p : Public) : List Access :=
  readAt p.entry 6 (address p.src p.skip) 1 ::
    Quic.DerIntPut.sites p.entry ([10] ++ if p.skip = 31 then [] else [14])

theorem scanExit {l s} (h : Loaded l s) {t : RAMMachine}
    (st : ScanState l s t (key l s).skip) :
    ∃ u, Executes (scanExitTrace (key l s)) t u ∧ HeaderState l s u := by
  let p := key l s
  let b := l.actualEntry
  let a := address p.src p.skip
  let n := BitVec.ofNat 64 (32 - p.skip)
  let byte := liveByte s s.machine a
  let y := advance t .x14 (byte.setWidth 64) (address b 10)
  have hk : p.skip < 32 := sourceBound l s
  have currentByte : liveByte s t a = byte := by simp [byte,liveByte,st.mem]
  have rd : Executes [readAt b 6 a 1] t y := by
    have step := stepLoad h (j := p.skip) (i := 6) hk (Or.inl rfl) st.frame.1 st.pc st.source
    change Executes [readAt b 6 a 1] t (advance t .x14 ((liveByte s t a).setWidth 64) (address b 10)) at step
    rw [currentByte] at step
    exact step
  have fy : MachineFrame s y := st.frame.advance _ _ _ (by simp [ScratchRegister])
  have yn : y.regs.get? .x13 = some n := by simp [y,advance,read_put_other,st.count] <;> rfl
  have yo : y.regs.get? .x16 = some 1#64 := by simp [y,advance,read_put_other,st.one]
  have chk := stepBranch h BranchAt.last fy.1 (atAdvance _ _ _ _) n 1#64 (runX13 yn) (runX16 yo)
  by_cases last : p.skip = 31
  · let u := setPCs y (address b 22)
    have eq : n = 1#64 := by simp [n,last]
    have step : Executes [event b 10] y u := by simpa [u,b,branchTest,eq] using chk
    refine ⟨u, ?_, ?_⟩
    · change Executes (scanExitTrace p) t u
      simpa [scanExitTrace,last,a,b,Quic.DerIntPut.sites] using rd.append step
    · exact ⟨atSetPCs _ _, by simp [u,y,setPCs,advance,read_put_other,st.source],
        by simp [u,y,setPCs,advance,read_put_other,st.count],
        by simp [u,y,setPCs,advance,read_put_other,read_put,byte,a,p],
        by simp [u,y,setPCs,advance,read_put_other,st.destination],
        by simp [u,y,setPCs,advance,read_put_other,st.written],
        st.mem, fy.pcs _⟩
  · let z := setPCs y (address b 14)
    have neq : n ≠ 1#64 := by
      change BitVec.ofNat 64 (32 - p.skip) ≠ BitVec.ofNat 64 1
      exact fun e => by have q := (natWordEq (32 - p.skip) 1 (by omega) (by decide)).mp e; omega
    have step : Executes [event b 10] y z := by simpa [z,b,branchTest,neq] using chk
    have fz := fy.pcs (address b 14)
    have zr : z.regs.get? .x14 = some (byte.setWidth 64) := by simp [z,y,setPCs,advance,read_put_other,read_put]
    have nz : byte ≠ 0#8 := by
      intro zero
      let input := slice (liveByte s s.machine) p.src 32
      have size : input.length = 32 := length_slice _ _ _
      have within : p.skip + 1 < input.length := by omega
      have idx : p.skip < input.length := by omega
      apply scan_stop (xs := input) (by exact within)
      change input[p.skip]?.getD 0 = 0
      rw [List.getElem?_eq_getElem idx, Option.getD_some, slice_get _ _ _ _ hk]
      change UInt8.ofBitVec byte = 0
      rw [zero]
      rfl
    have nz64 : byte.setWidth 64 ≠ 0#64 := by
      intro e; apply nz
      have eq := congrArg (BitVec.setWidth 8) e
      bv_omega
    let u := setPCs z (address b 22)
    have finish : Executes [event b 14] z u := by
      have term := stepBranch h BranchAt.nonzero fz.1 (atSetPCs _ _) (byte.setWidth 64) 0#64
        (runX14 zr) (runZero _)
      simpa [u,b,branchTest,bne_iff_ne,nz64] using term
    refine ⟨u, ?_, ?_⟩
    · simpa [scanExitTrace,last,show (key l s).skip = p.skip from rfl] using (rd.append step).append finish
    · exact ⟨atSetPCs _ _, by simp [u,z,y,setPCs,advance,read_put_other,st.source],
        by simp [u,z,y,setPCs,advance,read_put_other,st.count],
        by simp [u,z,y,setPCs,advance,read_put_other,read_put,byte,a,p],
        by simp [u,z,y,setPCs,advance,read_put_other,st.destination],
        by simp [u,z,y,setPCs,advance,read_put_other,st.written],
        st.mem, fz.pcs _⟩

end Quic.DerIntPut.RISCV64
