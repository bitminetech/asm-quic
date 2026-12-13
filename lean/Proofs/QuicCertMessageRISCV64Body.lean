import Proofs.QuicCertMessageRISCV64Steps
import Proofs.QuicCertMessageBaseline

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def MachineFrame (s : Guest) (t : RAMMachine) : Prop :=
  ProtectedFrame s.footprint s.machine t ∧
    {t with regs := s.machine.regs, mem := s.machine.mem} = s.machine

theorem MachineFrame.refl (s : Guest) : MachineFrame s s.machine :=
  ⟨frame_refl _ _, rfl⟩

theorem MachineFrame.advance {s : Guest} {t : RAMMachine} (f : MachineFrame s t)
    (reg : Register) (v : RegisterType reg) (a : Address) (scratch : ScratchRegister reg) :
    MachineFrame s (advance t reg v a) :=
  ⟨frame_trans f.1 (frameAdvance _ _ _ _ _ scratch), f.2⟩

theorem MachineFrame.pcs {s : Guest} {t : RAMMachine} (f : MachineFrame s t) (a : Address) :
    MachineFrame s (setPCs t a) :=
  ⟨frame_trans f.1 (frameSetPCs _ _ _), f.2⟩

theorem startReg {l s} (h : Loaded l s) (r : Register)
    (hr : r ∈ [.x2,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]) [Inhabited (RegisterType r)] :
    s.machine.regs.get? r = some (reg s.machine r) := by
  have hs := h.registers r hr
  cases e : s.machine.regs.get? r <;> simp [reg, e] at hs ⊢

theorem addOne (p : Address) (i : Nat) : address p i + 1#64 = address p (i+1) := by simp [address, atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem subSmall (n : Nat) (hn : 0 < n) (hb : n < 65536) :
    BitVec.ofNat 64 n + (-1#64) = BitVec.ofNat 64 (n - 1) := by
  have eq : BitVec.ofNat 64 n + (-1#64) = BitVec.ofNat 64 n - 1#64 := by bv_omega
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : n < 2^64),
    Nat.mod_eq_of_lt (by omega : n - 1 < 2^64)]
  omega

theorem natWordEq (a b : Nat) (ha : a < 65536) (hb : b < 65536) :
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


theorem runX12 {t : RAMMachine} {v : Address} (h : t.regs.get? .x12 = some v) (pc : Address) :
    (rX_bits (r 12)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x12 _ (inStage t _ _ _ (by decide) h)]

theorem runX17 {t : RAMMachine} {v : Address} (h : t.regs.get? .x17 = some v) (pc : Address) :
    (rX_bits (r 17)).run (put t .nextPC pc) = .ok v (put t .nextPC pc) := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
    run_read _ .x17 _ (inStage t _ _ _ (by decide) h)]


theorem readX10 {t : RAMMachine} {v : Address} (h : t.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run t = .ok v t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ h]

theorem readX11 {t : RAMMachine} {v : Address} (h : t.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run t = .ok v t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ h]

def byteStore (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (next : Address) : RAMMachine :=
  put (patchRAM (put t .nextPC next) (s.physicalAt a) v) .PC next

def wordStore (s : Guest) (t : RAMMachine) (a : Address) (v next : Address) : RAMMachine :=
  put (patchWord (put t .nextPC next) (s.physicalAt a) v) .PC next

theorem MachineFrame.storeByte {l s t} (entry : Loaded l s) (f : MachineFrame s t)
    (a : Address) (writable : Writable (key l s) a) (v : BitVec 8) (next : Address) :
    MachineFrame s (byteStore s t a v next) := by
  have n := frame_put s.footprint t .nextPC next (by simp [ScratchRegister])
  have b := frame_patch s.footprint (put t .nextPC next) (s.physicalAt a) v (entry.writeUnprotected a writable)
  exact ⟨frame_trans f.1 (frame_trans (frame_trans n b)
    (frame_put _ _ _ _ (by simp [ScratchRegister]))), f.2⟩

theorem MachineFrame.storeWord {l s t} (entry : Loaded l s) (f : MachineFrame s t)
    (v next : Address) : MachineFrame s (wordStore s t (key l s).written v next) := by
  have n := frame_put s.footprint t .nextPC next (by simp [ScratchRegister])
  have separate (i : Nat) (hi : i < 8) :
      ¬s.footprint (address (s.physicalAt (key l s).written) i).toNat := by
    change ¬s.footprint (atOffset (s.physicalAt (key l s).written) i).toNat
    rw [← entry.writtenContiguous i hi]
    exact entry.writeUnprotected _ (Or.inr (inside_offset entry.geometry.validWritten hi))
  have b := frame_patchWord s.footprint (put t .nextPC next) (s.physicalAt (key l s).written) v separate
  exact ⟨frame_trans f.1 (frame_trans (frame_trans n b)
    (frame_put _ _ _ _ (by simp [ScratchRegister]))), f.2⟩

theorem wordStore_regs (s : Guest) (t : RAMMachine) (a v n : Address) :
    (wordStore s t a v n).regs = (setPCs t n).regs := rfl

theorem byteStore_regs (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (n : Address) :
    (byteStore s t a v n).regs = (setPCs t n).regs := rfl

theorem wordStore_mem (s : Guest) (t : RAMMachine) (a v n : Address) :
    (wordStore s t a v n).mem = (patchWord t (s.physicalAt a) v).mem := rfl

theorem byteStore_mem (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (n : Address) :
    (byteStore s t a v n).mem = (patchRAM t (s.physicalAt a) v).mem := rfl

theorem patchWord_mem_congr {s t : RAMMachine} (mem : t.mem = s.mem) (a v : Address) :
    (patchWord t a v).mem = (patchWord s a v).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing t s with
  | nil => exact mem
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [patchRAM, mem]

theorem frameLiveByte {l s} (h : Loaded l s) {t : RAMMachine}
    (f : MachineFrame s t) (ok : successful (key l s)) (i : Nat) (hi : i < (key l s).count) :
    liveByte s t (address (input (key l s)) i) = liveByte s s.machine (address (input (key l s)) i) := by
  unfold liveByte
  have covered : (inputRegion (key l s)).Contains (address (input (key l s)) i) :=
    inside_offset (input_valid h.geometry ok) (by rwa [input_size ok])
  rw [← f.1.2 _ (h.sourceProtected _ (input_contains ok covered))]

structure CopyState (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (i : Nat) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry (if i = (key l s).count then 148 else 124))
  source : t.regs.get? .x10 = some (address (input (key l s)) i)
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 ((key l s).count - i))
  destination : t.regs.get? .x12 = some (address (output (key l s)) (11 + i))
  written : t.regs.get? .x13 = some (key l s).written
  total : t.regs.get? .x17 = some (BitVec.ofNat 64 (size (key l s)))
  frame : MachineFrame s t

def events (base : Address) (sites : List Nat) := sites.map (event base)

def copyStepTrace (p : Public) (i : Nat) : List Access :=
  [readAt p.entry 124 (address (input p) i) 1,
    writeAt p.entry 128 (address (output p) (11 + i)) 1] ++
    events p.entry [132,136,140,144]

def copyTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (copyStepTrace p)

def copyMem (p : Public) (s : Guest) (initial : RAMMachine) : Nat → RAMMachine
  | 0 => initial
  | i+1 => patchRAM (copyMem p s initial i)
      (s.physicalAt (address (output p) (11 + i)))
      (liveByte s s.machine (address (input p) i))

theorem copyStep {l s} (h : Loaded l s) {t : RAMMachine} (initial : RAMMachine) (i : Nat)
    (ok : successful (key l s)) (hi : i < (key l s).count) (st : CopyState l s t i)
    (mem : t.mem = (copyMem (key l s) s initial i).mem) :
    ∃ u, Executes (copyStepTrace (key l s) i) t u ∧
      CopyState l s u (i+1) ∧ u.mem = (copyMem (key l s) s initial (i+1)).mem := by
  let p := key l s
  let b := l.actualEntry
  let n := p.count
  let a := address (input p) i
  let d := address (output p) (11 + i)
  let value := liveByte s s.machine a
  let cnt := BitVec.ofNat 64 (n - i)
  have hi' : i < n := hi
  have countBound : n < 65536 := by have small := ((status_success _).mp ok).2.1; unfold maxCertificate at small; exact Nat.lt_of_le_of_lt small (by decide)
  have dd : 11 + i < size p := by unfold size messageSize; omega
  have beforeEnd : i ≠ n := by omega
  have pc : t.regs.get? .PC = some (address b 124) := by
    have cur := st.pc
    change t.regs.get? .PC = some (address b (if i = n then 148 else 124)) at cur
    simpa [beforeEnd] using cur
  let t128 := advance t .x15 (value.setWidth 64) (address b 128)
  have readLive : liveByte s t a = value := frameLiveByte h st.frame ok _ hi
  have e124 : Executes [readAt b 124 a 1] t t128 := by
    have addr : a + sign_extend (m := 64) (0 : BitVec 12) = a := by
      change a + 0#64 = a
      simp
    have scope : ReadScope (key l s) (a + sign_extend (m := 64) (0 : BitVec 12)) 1 := by
      rw [addr]
      exact Or.inr ⟨rfl, input_contains ok (inside_offset (input_valid h.geometry ok) (by rwa [input_size ok]))⟩
    have exe := stepRead h ReadAt.copy rfl st.frame.1 pc a (readX10 st.source) (runX10 st.source)
      scope (Nat.mod_one _)
    rw [addr] at exe
    change Executes [readAt b 124 a 1] t
      (advance t .x15 ((liveByte s t a).setWidth 64) (address b 128)) at exe
    rw [readLive] at exe
    exact exe
  have f128 : MachineFrame s t128 := st.frame.advance _ _ _ (by simp [ScratchRegister])
  have ptr128 : t128.regs.get? .x12 = some d := by
    simp [t128,advance,read_put_other,st.destination] <;> rfl
  have a128 : t128.regs.get? .x10 = some a := by
    simp [t128,advance,read_put_other,st.source] <;> rfl
  have rd128 : t128.regs.get? .x15 = some (value.setWidth 64) := by
    simp [t128,advance,read_put,read_put_other]
  let t132 := byteStore s t128 d value (address b 132)
  have low : (value.setWidth 64).truncate 8 = value := by
    simp [BitVec.truncate]
  have e128 : Executes [writeAt b 128 d 1] t128 t132 := by
    have exe := stepStoreByte h StoreAt.copy ok dd f128.1 (atAdvance _ _ _ _) d (value.setWidth 64)
      ptr128 (runX15 rd128) (by simp [show sign_extend (m := 64) 0#12 = 0#64 by decide, d] <;> rfl)
    simpa only [low] using exe
  have f132 : MachineFrame s t132 := f128.storeByte h d
    (Or.inl (output_contains h.geometry ok (inside_offset (output_valid h.geometry ok) (by rwa [output_size ok])))) value (address b 132)
  have a132 : t132.regs.get? .x10 = some a := by simp [t132,byteStore_regs,setPCs,read_put_other,a128]
  let t136 := advance t132 .x10 (a + 1#64) (address b 136)
  have e132 : Executes [event b 132] t132 t136 :=
    stepAdd h AddAt.copySrc rfl f132.1 (atSetPCs _ _) a (runX10 a132 _)
  have f136 : MachineFrame s t136 := f132.advance _ _ _ (by simp [ScratchRegister])
  have d136 : t136.regs.get? .x12 = some d := by
    simp [t136,t132,byteStore_regs,advance,setPCs,read_put_other,ptr128]
  let t140 := advance t136 .x12 (d + 1#64) (address b 140)
  have e136 : Executes [event b 136] t136 t140 :=
    stepAdd h AddAt.copyDst rfl f136.1 (atAdvance _ _ _ _) d (runX12 d136 _)
  have f140 : MachineFrame s t140 := f136.advance _ _ _ (by simp [ScratchRegister])
  have c140 : t140.regs.get? .x14 = some cnt := by
    simp [t140,t136,t132,t128,byteStore_regs,advance,setPCs,read_put_other,st.count] <;> rfl
  let v := BitVec.ofNat 64 (n - (i+1))
  let t144 := advance t140 .x14 v (address b 144)
  have nextCount : cnt + (-1#64) = v := by
    dsimp only [cnt,v]
    rw [subSmall (n - i) (by omega) (by omega), show n - i - 1 = n - (i+1) by omega]
  have e140 : Executes [event b 140] t140 t144 := by
    have exe := stepAdd h AddAt.copyCnt rfl f140.1 (atAdvance _ _ _ _) cnt (runX14 c140 _)
    change Executes [event b 140] t140 (advance t140 .x14 (cnt + (-1#64)) (address b 144)) at exe
    rw [nextCount] at exe
    exact exe
  have f144 : MachineFrame s t144 := f140.advance _ _ _ (by simp [ScratchRegister])
  have c144 : t144.regs.get? .x14 = some v := by simp [t144,advance,read_put,read_put_other]
  have done : v = 0#64 ↔ i + 1 = n := by
    change BitVec.ofNat 64 (n - (i+1)) = BitVec.ofNat 64 0 ↔ i + 1 = n
    rw [natWordEq _ _ (by omega) (by decide)]
    omega
  let tail := address b (if i + 1 = n then 148 else 124)
  let u := setPCs t144 tail
  have e144 : Executes [event b 144] t144 u := by
    have exe := stepBranch h BranchAt.copy f144.1 (atAdvance _ _ _ _) v 0#64 (runX14 c144) (runZero _)
    by_cases hlast : i + 1 = n
    · have hv := done.mpr hlast
      simpa [u,tail,hlast,branchTest,hv,b] using exe
    · have hv : v ≠ 0#64 := fun eq => hlast (done.mp eq)
      simpa [u,tail,hlast,branchTest,bne_iff_ne,hv,b] using exe
  refine ⟨u, (((((e124.append e128).append e132).append e136).append e140).append e144), ?_, ?_⟩
  · refine ⟨atSetPCs _ _, ?_, ?_, ?_, ?_, ?_, f144.pcs _⟩
    · simp [u,t144,t140,t136,setPCs,advance,read_put,read_put_other,a,addOne,Nat.add_assoc]
      <;> rfl
    · simp [u,t144,setPCs,advance,read_put,read_put_other,v] <;> rfl
    · simp [u,t144,t140,setPCs,advance,read_put,read_put_other,d,addOne,Nat.add_assoc]
      <;> rfl
    · simp [u,t144,t140,t136,t132,t128,byteStore_regs,advance,setPCs,read_put_other,st.written]
    · simp [u,t144,t140,t136,t132,t128,byteStore_regs,advance,setPCs,read_put_other,st.total]
  · change (patchRAM t (s.physicalAt d) value).mem = (copyMem p s initial (i+1)).mem
    change t.mem = (copyMem p s initial i).mem at mem
    simp [copyMem,patchRAM,mem,d,value,a]

theorem copyLoop {l s} (h : Loaded l s) {t : RAMMachine} (initial : RAMMachine) (ok : successful (key l s)) (st : CopyState l s t 0)
    (head : t.mem = initial.mem) (i : Nat) (hi : i ≤ (key l s).count) :
    ∃ u, Executes (copyTrace (key l s) i) t u ∧ CopyState l s u i ∧
      u.mem = (copyMem (key l s) s initial i).mem := by
  induction i with
  | zero => exact ⟨t, .stop t, st, head⟩
  | succ i ih =>
    obtain ⟨m, ran, st', m'⟩ := ih (by omega)
    obtain ⟨u, it, out, o'⟩ := copyStep h initial i ok (by omega) st' m'
    refine ⟨u, ?_, out, o'⟩
    rw [copyTrace,List.range_succ,List.flatMap_append]
    exact ran.append it

end Quic.CertMessage.RISCV64
