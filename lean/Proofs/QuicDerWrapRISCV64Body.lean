import Proofs.QuicDerWrapRISCV64Steps
import Proofs.QuicDerWrapBaseline

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerWrap.RISCV64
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
    (f : MachineFrame s t) (i : Nat) (hi : i < (key l s).count) :
    liveByte s t (address (input (key l s)) i) = liveByte s s.machine (address (input (key l s)) i) := by
  unfold liveByte
  have covered : (inputRegion (key l s)).Contains (address (input (key l s)) i) :=
    inside_offset (input_valid h.geometry) hi
  rw [← f.1.2 _ (h.sourceProtected _ covered)]

structure CopyState (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (i : Nat) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry (if i = (key l s).count then 102 else 86))
  source : t.regs.get? .x10 = some (address (input (key l s)) i)
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 ((key l s).count - i))
  destination : t.regs.get? .x12 = some (address (output (key l s)) (headerSize (key l s).count + i))
  frame : MachineFrame s t

def events (base : Address) (sites : List Nat) := sites.map (event base)

def copyStepTrace (p : Public) (i : Nat) : List Access :=
  [readAt p.entry 86 (address (input p) i) 1,
    writeAt p.entry 90 (address (output p) (headerSize p.count + i)) 1] ++
    events p.entry [94,96,98,100]

def copyTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (copyStepTrace p)

def copyMem (p : Public) (s : Guest) (initial : RAMMachine) : Nat → RAMMachine
  | 0 => initial
  | i+1 => patchRAM (copyMem p s initial i)
      (s.physicalAt (address (output p) (headerSize p.count + i)))
      (liveByte s s.machine (address (input p) i))

theorem copyStep {l s} (h : Loaded l s) {t : RAMMachine} (initial : RAMMachine) (i : Nat)
    (hi : i < (key l s).count) (st : CopyState l s t i)
    (mem : t.mem = (copyMem (key l s) s initial i).mem) :
    ∃ u, Executes (copyStepTrace (key l s) i) t u ∧
      CopyState l s u (i+1) ∧ u.mem = (copyMem (key l s) s initial (i+1)).mem := by
  let p := key l s
  let b := l.actualEntry
  let n := p.count
  let a := address (input p) i
  let d := address (output p) (headerSize p.count + i)
  let value := liveByte s s.machine a
  let cnt := BitVec.ofNat 64 (n - i)
  have hi' : i < n := hi
  have countBound : n < 65536 := h.geometry.countBound
  have dd : headerSize p.count + i < size p := by unfold size; omega
  have beforeEnd : i ≠ n := by omega
  have pc : t.regs.get? .PC = some (address b 86) := by
    have cur := st.pc
    change t.regs.get? .PC = some (address b (if i = n then 102 else 86)) at cur
    simpa [beforeEnd] using cur
  let t90 := advance t .x15 (value.setWidth 64) (address b 90)
  have readLive : liveByte s t a = value := frameLiveByte h st.frame _ hi
  have e86 : Executes [readAt b 86 a 1] t t90 := by
    have addr : a + sign_extend (m := 64) (0 : BitVec 12) = a := by
      change a + 0#64 = a
      simp
    have scope : ReadScope (key l s) (a + sign_extend (m := 64) (0 : BitVec 12)) 1 := by
      rw [addr]
      exact Or.inr ⟨rfl, Or.inr (inside_offset (input_valid h.geometry) hi)⟩
    have exe := stepRead h ReadAt.copy rfl st.frame.1 pc a (readX10 st.source) (runX10 st.source)
      scope (Nat.mod_one _)
    rw [addr] at exe
    change Executes [readAt b 86 a 1] t
      (advance t .x15 ((liveByte s t a).setWidth 64) (address b 90)) at exe
    rw [readLive] at exe
    exact exe
  have f90 : MachineFrame s t90 := st.frame.advance _ _ _ (by simp [ScratchRegister])
  have ptr90 : t90.regs.get? .x12 = some d := by
    simp [t90,advance,read_put_other,st.destination] <;> rfl
  have a90 : t90.regs.get? .x10 = some a := by
    simp [t90,advance,read_put_other,st.source] <;> rfl
  have rd90 : t90.regs.get? .x15 = some (value.setWidth 64) := by
    simp [t90,advance,read_put,read_put_other]
  let t94 := byteStore s t90 d value (address b 94)
  have low : (value.setWidth 64).truncate 8 = value := by
    simp [BitVec.truncate]
  have e90 : Executes [writeAt b 90 d 1] t90 t94 := by
    have exe := stepStoreByte h StoreAt.copy dd f90.1 (atAdvance _ _ _ _) d (value.setWidth 64)
      ptr90 (runX15 rd90) (by simp [show sign_extend (m := 64) 0#12 = 0#64 by decide, d] <;> rfl)
    simpa only [low] using exe
  have f94 : MachineFrame s t94 := f90.storeByte h d
    (Or.inl (output_contains h.geometry (inside_offset (output_valid h.geometry) dd))) value (address b 94)
  have a94 : t94.regs.get? .x10 = some a := by simp [t94,byteStore_regs,setPCs,read_put_other,a90]
  let t96 := advance t94 .x10 (a + 1#64) (address b 96)
  have e94 : Executes [event b 94] t94 t96 :=
    stepAdd h AddAt.copySrc rfl f94.1 (atSetPCs _ _) a (runX10 a94 _)
  have f96 : MachineFrame s t96 := f94.advance _ _ _ (by simp [ScratchRegister])
  have d96 : t96.regs.get? .x12 = some d := by
    simp [t96,t94,byteStore_regs,advance,setPCs,read_put_other,ptr90]
  let t98 := advance t96 .x12 (d + 1#64) (address b 98)
  have e96 : Executes [event b 96] t96 t98 :=
    stepAdd h AddAt.copyDst rfl f96.1 (atAdvance _ _ _ _) d (runX12 d96 _)
  have f98 : MachineFrame s t98 := f96.advance _ _ _ (by simp [ScratchRegister])
  have c98 : t98.regs.get? .x14 = some cnt := by
    simp [t98,t96,t94,t90,byteStore_regs,advance,setPCs,read_put_other,st.count] <;> rfl
  let v := BitVec.ofNat 64 (n - (i+1))
  let t100 := advance t98 .x14 v (address b 100)
  have nextCount : cnt + (-1#64) = v := by
    dsimp only [cnt,v]
    rw [subSmall (n - i) (by omega) (by omega), show n - i - 1 = n - (i+1) by omega]
  have e98 : Executes [event b 98] t98 t100 := by
    have exe := stepAdd h AddAt.copyCnt rfl f98.1 (atAdvance _ _ _ _) cnt (runX14 c98 _)
    change Executes [event b 98] t98 (advance t98 .x14 (cnt + (-1#64)) (address b 100)) at exe
    rw [nextCount] at exe
    exact exe
  have f100 : MachineFrame s t100 := f98.advance _ _ _ (by simp [ScratchRegister])
  have c100 : t100.regs.get? .x14 = some v := by simp [t100,advance,read_put,read_put_other]
  have done : v = 0#64 ↔ i + 1 = n := by
    change BitVec.ofNat 64 (n - (i+1)) = BitVec.ofNat 64 0 ↔ i + 1 = n
    rw [natWordEq _ _ (by omega) (by decide)]
    omega
  let tail := address b (if i + 1 = n then 102 else 86)
  let u := setPCs t100 tail
  have e100 : Executes [event b 100] t100 u := by
    have exe := stepBranch h BranchAt.copy f100.1 (atAdvance _ _ _ _) v 0#64 (runX14 c100) (runZero _)
    by_cases hlast : i + 1 = n
    · have hv := done.mpr hlast
      simpa [u,tail,hlast,branchTest,hv,b] using exe
    · have hv : v ≠ 0#64 := fun eq => hlast (done.mp eq)
      simpa [u,tail,hlast,branchTest,bne_iff_ne,hv,b] using exe
  refine ⟨u, (((((e86.append e90).append e94).append e96).append e98).append e100), ?_, ?_⟩
  · refine ⟨atSetPCs _ _, ?_, ?_, ?_, f100.pcs _⟩
    · simp [u,t100,t98,t96,setPCs,advance,read_put,read_put_other,a,addOne,Nat.add_assoc]
      <;> rfl
    · simp [u,t100,setPCs,advance,read_put,read_put_other,v] <;> rfl
    · simp [u,t100,t98,setPCs,advance,read_put,read_put_other,d,addOne,Nat.add_assoc]
      <;> rfl
  · change (patchRAM t (s.physicalAt d) value).mem = (copyMem p s initial (i+1)).mem
    change t.mem = (copyMem p s initial i).mem at mem
    simp [copyMem,patchRAM,mem,d,value,a]

theorem copyLoop {l s} (h : Loaded l s) {t : RAMMachine} (initial : RAMMachine) (st : CopyState l s t 0)
    (head : t.mem = initial.mem) (i : Nat) (hi : i ≤ (key l s).count) :
    ∃ u, Executes (copyTrace (key l s) i) t u ∧ CopyState l s u i ∧
      u.mem = (copyMem (key l s) s initial i).mem := by
  induction i with
  | zero => exact ⟨t, .stop t, st, head⟩
  | succ i ih =>
    obtain ⟨m, ran, st', m'⟩ := ih (by omega)
    obtain ⟨u, it, out, o'⟩ := copyStep h initial i (by omega) st' m'
    refine ⟨u, ?_, out, o'⟩
    rw [copyTrace,List.range_succ,List.flatMap_append]
    exact ran.append it

end Quic.DerWrap.RISCV64
