import Proofs.QuicCvPutRISCV64Memory
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)


structure Copying (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (i : Nat) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry (if i = 32 then 308 else 288))
  src : t.regs.get? .x11 = some (address (key l s).hash i)
  dst : t.regs.get? .x12 = some (address (key l s).output (122 + i))
  lim : t.regs.get? .x6 = some (address (key l s).hash 32)
  fr : MachineFrame s t
  data : Writes (atOffset (key l s).output 8) (part (key l s) (liveByte s s.machine) i)
    (liveByte s s.machine) (liveByte s t)

theorem byteRegs (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (n : Address) :
    (byteStore s t a v n).regs = (setPCs t n).regs := rfl

theorem copyStep {l s t} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity)
    (i : Nat) (hi : i < 32) (h : Copying l s t i) :
    ∃ u, Executes (events (key l s) (turn i)) t u ∧ Copying l s u (i+1) := by
  let k := key l s
  let b := l.actualEntry
  let a := address k.hash i
  let d := address k.output (122 + i)
  let val := liveByte s t a
  let r1 := advance t .x5 (val.setWidth 64) (address b 292)
  let r2 := byteStore s r1 d val (address b 296)
  let r3 := advance r2 .x11 (a+1#64) (address b 300)
  let r4 := advance r3 .x12 (d+1#64) (address b 304)
  have pc := h.pc
  rw [if_neg (by omega : i ≠ 32)] at pc
  have load : Executes [readAt b 288 a 1] t r1 := by
    have zero : a + sign_extend (m := 64) (0 : BitVec 12) = a := BitVec.add_zero _
    have rd := stepRead e .copy rfl h.fr.1 pc a (readX11 h.src) (runX11 h.src)
      (by rw [zero]; exact .inr ⟨rfl,inside_offset
        (e.geometry.validReads (hashRegion k) (by simp [readLoans,k])) hi⟩) (Nat.mod_one _)
    rw [zero] at rd
    exact rd
  have f1 : MachineFrame s r1 := h.fr.advance _ _ _ (by simp [ScratchRegister])
  have rd1 : r1.regs.get? .x12 = some d := by simp [r1,advance,read_put_other,h.dst] <;> rfl
  have v1 : r1.regs.get? .x5 = some (val.setWidth 64) := by simp [r1,advance,read_put_other,read_put]
  have valid : ByteStore (122 + i) := by change 120 ≤ 122 + i ∧ 122 + i < 154; omega
  have store : Executes [writeAt b 292 d 1] r1 r2 := by
    have zero : d + sign_extend (m := 64) (0 : BitVec 12) = d := BitVec.add_zero _
    have low : (val.setWidth 64).truncate 8 = val := by simp [BitVec.truncate]
    have st := stepStoreByte e .copy ok valid f1.1 (atAdvance _ _ _ _) d (val.setWidth 64)
      rd1 (runX5 v1) zero
    rw [low] at st
    exact st
  obtain ⟨f2,w⟩ := MachineFrame.storeByte e f1 ok _ valid val (address b 296)
  have src2 : r2.regs.get? .x11 = some a := by
    simp [r2,r1,byteRegs,setPCs,advance,read_put_other,h.src] <;> rfl
  have inc1 : Executes [event b 296] r2 r3 :=
    stepAdd e .source rfl f2.1 (atSetPCs _ _) a (runX11 src2 _)
  have f3 : MachineFrame s r3 := f2.advance _ _ _ (by simp [ScratchRegister])
  have dst3 : r3.regs.get? .x12 = some d := by
    simp [r3,r2,byteRegs,setPCs,advance,read_put_other,rd1]
  have inc2 : Executes [event b 300] r3 r4 :=
    stepAdd e .destination rfl f3.1 (atAdvance _ _ _ _) d (runX12 dst3 _)
  have f4 : MachineFrame s r4 := f3.advance _ _ _ (by simp [ScratchRegister])
  have a4 : r4.regs.get? .x11 = some (a+1#64) := by
    simp [r4,r3,advance,read_put,read_put_other]
  have z4 : r4.regs.get? .x6 = some (address k.hash 32) := by
    simp [r4,r3,r2,r1,byteRegs,setPCs,advance,read_put_other,h.lim] <;> rfl
  let next := address b (if i+1 = 32 then 308 else 288)
  have br : Executes [event b 304] r4 (setPCs r4 next) := by
    have test := stepBranch e .copy f4.1 (atAdvance _ _ _ _) _ _ (runX11 a4) (runX6 z4)
    have same : a+1#64 = address k.hash 32 ↔ i+1 = 32 := by
      unfold a
      rw [addOne]
      unfold address atOffset
      constructor
      · intro eq
        have z := congrArg (fun x : Address => x - k.hash) eq
        simp only [BitVec.add_comm k.hash,BitVec.add_sub_cancel] at z
        simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)] using congrArg BitVec.toNat z
      · intro eq; rw [eq]
    by_cases ex : i+1 = 32 <;> simpa [branchTest,same,next,ex,b] using test
  refine ⟨_,load.append (store.append (inc1.append (inc2.append br))),
    ⟨atSetPCs _ _,?_,?_,?_,f4.pcs _,extendPart e.geometry ok i hi h.data w⟩⟩
  · simp [setPCs,read_put_other,a4,a,addOne,k]
  · simp [setPCs,r4,read_put_other,read_put,advance,d,addOne,k,Nat.add_assoc]
  · simp [setPCs,read_put_other,z4,k]

theorem copyRun {l s t} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity)
    (i n : Nat) (len : i+n = 32) (h : Copying l s t i) :
    ∃ u, Executes (events (key l s) (loop i n)) t u ∧ Copying l s u 32 := by
  induction n generalizing i t with
  | zero =>
    have : i = 32 := len
    subst i
    exact ⟨t,.stop _,h⟩
  | succ n ih =>
    obtain ⟨v,first,next⟩ := copyStep e ok i (by omega) h
    obtain ⟨u,tail,last⟩ := ih _ (by omega) next
    refine ⟨u,?_,last⟩
    rw [loop,events,List.map_append]
    exact first.append tail

end Quic.CvPut.RISCV64
