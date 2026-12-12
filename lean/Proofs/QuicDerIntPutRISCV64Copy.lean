import Proofs.QuicDerIntPutRISCV64Header

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def copyStepTrace (p : Public) (i : Nat) : List Access :=
  [readAt p.entry 62 (address p.src (p.skip + i)) 1, writeAt p.entry 66 (address p.dst (p.prefixSize + i)) 1] ++
    Quic.DerIntPut.sites p.entry [70,72,74,76]

def copyTrace (p : Public) (n : Nat) : List Access :=
  (List.range n).flatMap (copyStepTrace p)

def copyMem (p : Public) (s : Guest) : Nat → RAMMachine
  | 0 => headerMem p s
  | i+1 => patchRAM (copyMem p s i) (s.physicalAt (address p.dst (p.prefixSize + i)))
      (liveByte s s.machine (address p.src (p.skip + i)))

theorem prefixSize_bound (p : Public) : p.prefixSize ≤ 3 := by
  unfold Public.prefixSize
  split <;> decide

theorem copyStep {l s} (h : Loaded l s) {t : RAMMachine} (i : Nat)
    (hi : i < 32 - (key l s).skip) (st : CopyState l s t i)
    (mem : t.mem = (copyMem (key l s) s i).mem) :
    ∃ u, Executes (copyStepTrace (key l s) i) t u ∧
      CopyState l s u (i+1) ∧ u.mem = (copyMem (key l s) s (i+1)).mem := by
  let p := key l s
  let b := l.actualEntry
  let n := 32 - p.skip
  let a := address p.src (p.skip + i)
  let d := address p.dst (p.prefixSize + i)
  let value := liveByte s s.machine a
  let cnt := BitVec.ofNat 64 (n - i)
  have hi' : i < n := hi
  have n32 : n ≤ 32 := Nat.sub_le _ _
  have ds : p.skip + i < 32 := by dsimp [n] at hi'; omega
  have dd : p.prefixSize + i < 35 := by have := prefixSize_bound p; omega
  have beforeEnd : i ≠ n := by omega
  have pc : t.regs.get? .PC = some (address b 62) := by
    have cur := st.pc
    change t.regs.get? .PC = some (address b (if i = n then 78 else 62)) at cur
    simpa [beforeEnd] using cur
  let t66 := advance t .x14 (value.setWidth 64) (address b 66)
  have readLive : liveByte s t a = value := frameLiveByte h st.frame _ ds
  have e62 : Executes [readAt b 62 a 1] t t66 := by
    have exe := stepLoad h (j := p.skip + i) (i := 62) ds (Or.inr rfl) st.frame.1 pc st.source
    change Executes [readAt b 62 a 1] t (advance t .x14 ((liveByte s t a).setWidth 64) (address b 66)) at exe
    rw [readLive] at exe
    exact exe
  have f66 : MachineFrame s t66 := st.frame.advance _ _ _ (by simp [ScratchRegister])
  have ptr66 : t66.regs.get? .x11 = some d := by
    simp [t66,advance,read_put_other,st.destination] <;> rfl
  have a66 : t66.regs.get? .x10 = some a := by
    simp [t66,advance,read_put_other,st.source] <;> rfl
  have rd66 : t66.regs.get? .x14 = some (value.setWidth 64) := by
    simp [t66,advance,read_put,read_put_other]
  let t70 := byteStore s t66 d value (address b 70)
  have low : (value.setWidth 64).truncate 8 = value := by
    simp [BitVec.truncate]
  have e66 : Executes [writeAt b 66 d 1] t66 t70 := by
    have exe := stepStoreByte h StoreAt.copy dd f66.1 (atAdvance _ _ _ _) d (value.setWidth 64)
      ptr66 (runX14 rd66) (by simp [show sign_extend (m := 64) 0#12 = 0#64 by decide, d] <;> rfl)
    simpa only [low] using exe
  have f70 : MachineFrame s t70 := f66.storeByte h d
    (Or.inl (contains_address h.geometry.destinationValid dd)) value (address b 70)
  have a70 : t70.regs.get? .x10 = some a := by simp [t70,byteStore_regs,setPCs,read_put_other,a66]
  let t72 := advance t70 .x10 (a + 1#64) (address b 72)
  have e70 : Executes [event b 70] t70 t72 :=
    stepAdd h AddAt.copySrc rfl f70.1 (atSetPCs _ _) a (runX10 a70 _)
  have f72 : MachineFrame s t72 := f70.advance _ _ _ (by simp [ScratchRegister])
  have d72 : t72.regs.get? .x11 = some d := by
    simp [t72,t70,byteStore_regs,advance,setPCs,read_put_other,ptr66]
  let t74 := advance t72 .x11 (d + 1#64) (address b 74)
  have e72 : Executes [event b 72] t72 t74 :=
    stepAdd h AddAt.copyDst rfl f72.1 (atAdvance _ _ _ _) d (runX11 d72 _)
  have f74 : MachineFrame s t74 := f72.advance _ _ _ (by simp [ScratchRegister])
  have c74 : t74.regs.get? .x13 = some cnt := by
    simp [t74,t72,t70,t66,byteStore_regs,advance,setPCs,read_put_other,st.count] <;> rfl
  let v := BitVec.ofNat 64 (n - (i+1))
  let t76 := advance t74 .x13 v (address b 76)
  have nextCount : cnt + (-1#64) = v := by
    dsimp only [cnt,v]
    rw [subSmall (n - i) (by omega) (by omega), show n - i - 1 = n - (i+1) by omega]
  have e74 : Executes [event b 74] t74 t76 := by
    have exe := stepAdd h AddAt.copyCnt rfl f74.1 (atAdvance _ _ _ _) cnt (runX13 c74 _)
    change Executes [event b 74] t74 (advance t74 .x13 (cnt + (-1#64)) (address b 76)) at exe
    rw [nextCount] at exe
    exact exe
  have f76 : MachineFrame s t76 := f74.advance _ _ _ (by simp [ScratchRegister])
  have c76 : t76.regs.get? .x13 = some v := by simp [t76,advance,read_put,read_put_other]
  have done : v = 0#64 ↔ i + 1 = n := by
    change BitVec.ofNat 64 (n - (i+1)) = BitVec.ofNat 64 0 ↔ i + 1 = n
    rw [natWordEq _ _ (by omega) (by decide)]
    omega
  let tail := address b (if i + 1 = n then 78 else 62)
  let u := setPCs t76 tail
  have e76 : Executes [event b 76] t76 u := by
    have exe := stepBranch h BranchAt.copy f76.1 (atAdvance _ _ _ _) v 0#64 (runX13 c76) (runZero _)
    by_cases hlast : i + 1 = n
    · have hv := done.mpr hlast
      simpa [u,tail,hlast,branchTest,hv,b] using exe
    · have hv : v ≠ 0#64 := fun eq => hlast (done.mp eq)
      simpa [u,tail,hlast,branchTest,bne_iff_ne,hv,b] using exe
  refine ⟨u, (((((e62.append e66).append e70).append e72).append e74).append e76), ?_, ?_⟩
  · refine ⟨atSetPCs _ _, ?_, ?_, ?_, f76.pcs _⟩
    · simp [u,t76,t74,t72,setPCs,advance,read_put,read_put_other,a,addOne,Nat.add_assoc]
      <;> rfl
    · simp [u,t76,setPCs,advance,read_put,read_put_other,v] <;> rfl
    · simp [u,t76,t74,setPCs,advance,read_put,read_put_other,d,addOne,Nat.add_assoc]
      <;> rfl
  · change (patchRAM t (s.physicalAt d) value).mem = (copyMem p s (i+1)).mem
    change t.mem = (copyMem p s i).mem at mem
    simp [copyMem,patchRAM,mem,d,value,a]

theorem copyLoop {l s} (h : Loaded l s) {t : RAMMachine} (st : CopyState l s t 0)
    (head : t.mem = (headerMem (key l s) s).mem) (i : Nat) (hi : i ≤ 32 - (key l s).skip) :
    ∃ u, Executes (copyTrace (key l s) i) t u ∧ CopyState l s u i ∧
      u.mem = (copyMem (key l s) s i).mem := by
  induction i with
  | zero => exact ⟨t, .stop t, st, head⟩
  | succ i ih =>
    obtain ⟨m, ran, st', m'⟩ := ih (by omega)
    obtain ⟨u, it, out, o'⟩ := copyStep h i (by omega) st' m'
    refine ⟨u, ?_, out, o'⟩
    rw [copyTrace,List.range_succ,List.flatMap_append]
    exact ran.append it

end Quic.DerIntPut.RISCV64
