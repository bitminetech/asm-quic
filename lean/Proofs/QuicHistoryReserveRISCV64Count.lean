import Proofs.QuicHistoryReserveTestCount
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Acquired
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail

theorem run182 {data : Bytes} {x y : Address} (h : At c data 182 s)
    (ptr : s.regs.get? .x9 = some x) (rhs : s.regs.get? .x22 = some y) :
    let t := setReg (setReg (phase c s 186) .x6 (x+y)) .PC (Offset c.g.d.b.entry 186)
    Route c s [cpu c.g.d.key 182 []] t ∧ At c data 186 t := by
  let q := phase c s 186
  have get : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 9)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x9 _ get]
  refine ⟨tick (c := c) (i := 182) (t := setReg q .x6 (x+y)) 61 (by decide) rfl
    (by decide) h.2 h.1.stable 186 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have b : q.regs.get? .x22 = some y := (read_put_other _ _ _ _ (by decide)).trans rhs
    have rd' : (rX_bits (.Regidx 22)).run q = .ok y q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x22 _ b]
    change (execute_RTYPE (.Regidx 22) (.Regidx 9) (.Regidx 6) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 186).set .x6 (x+y) (by simp [scratch,saved]) (by decide)).atPC 186

theorem run186 {data : Bytes} {x : Address} (h : At c data 186 s)
    (ptr : s.regs.get? .x20 = some x) :
    let t := setReg (setReg (phase c s 188) .x24 x) .PC (Offset c.g.d.b.entry 188)
    Route c s [cpu c.g.d.key 186 []] t ∧ At c data 188 t := by
  let q := phase c s 188
  have get : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 20)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x20 _ get]
  refine ⟨tick (c := c) (i := 186) (t := setReg q .x24 x) 62 (by decide) rfl
    (by decide) h.2 h.1.stable 188 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 20) (.Regidx 0) (.Regidx 24) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 188).set .x24 x (by simp [scratch,saved]) (by decide)).atPC 188

theorem run188 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 188 s)
    (left : s.regs.get? .x21 = some x) (right : s.regs.get? .x6 = some y) (eq : y.toNat ≤ x.toNat ↔ P) :
    let pc := if P then 238 else 192
    let q := phase c s 192
    let t := setReg (if P then phase c q 238 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 188 []] t ∧ At c data pc t := by
  let q := phase c s 192
  have f := h.1.phaseAt 192
  have a : q.regs.get? .x21 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 21)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x21 _ a]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ b]
  have ge : zopz0zKzJ_u x y = true ↔ P := by
    rw [← eq];simp [zopz0zKzJ_u,Sail.BitVec.toNatInt] <;> omega
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 188) (t := phase c q 238) 63 (by decide) rfl
      (by decide) h.2 h.1.stable 192 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 238).atPC 238⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 188) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 188 + sign_extend (m := 64) (50 : BitVec 13) =
          Offset c.g.d.b.entry 238 := by
        change c.g.d.b.entry + 188#64 + (50#64) = c.g.d.b.entry + 238#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 238) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (50) (.Regidx 6) (.Regidx 21) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',ge.mpr ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 188) (t := q) 63 (by decide) rfl
      (by decide) h.2 h.1.stable 192 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 192⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (50) (.Regidx 6) (.Regidx 21) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',Bool.eq_false_iff.mpr (mt ge.mp ok),Bool.false_eq_true,if_false]
      all_goals rfl

theorem countBlock (small : c.g.d.a.requestSlots ≤ c.g.d.a.heap.bytes)
    (h : Invariant c .count c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte (if stays c.g.d then 238 else 192) t ∧
      Registers c t (.compare (payload c.g.d.a.historyBlock) c.g.d.a.history.capacity) ∧
      Registers c t .allocate ∧ Route c s (events c.g.d.key .count) t := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,src⟩ := h
  have h0 : At c c.g.d.a.readByte 182 s := ⟨ready,pc⟩
  obtain ⟨first,h1⟩ := run182 h0 r₂ r₆
  obtain ⟨mid,h2⟩ := run186 h1 (x := BitVec.ofNat 64 c.g.d.key.g.old)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₄])
  obtain ⟨last,h3⟩ := run188 (stays c.g.d) h2 (x := BitVec.ofNat 64 c.g.d.key.g.capacity)
    (y := BitVec.ofNat 64 (c.g.d.key.g.slots+c.g.d.key.g.count))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₅])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,BitVec.ofNat_add]) (capacityTest c.g.d small)
  refine ⟨_,h3,?_,?_,first.cons (mid.cons last)⟩ <;> by_cases ok : stays c.g.d <;>
    simp (config := {decide := true}) [Registers,ok,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,src,BitVec.ofNat_add] <;> exact ⟨rfl,rfl⟩

theorem keep (small : c.g.d.a.requestSlots ≤ c.g.d.a.heap.bytes) (fits : ¬ needsReplacement c.g.d.a)
    (h : Invariant c .count c.g.d.a.readByte s) :
    Reaches c s .count (.compare (payload c.g.d.a.historyBlock) c.g.d.a.history.capacity) c.g.d.a.readByte := by
  obtain ⟨t,ht,rt,_,route⟩ := countBlock small h
  rw [if_pos ((staysIff c.g.d).mpr fits)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ route trivial

theorem grow (small : c.g.d.a.requestSlots ≤ c.g.d.a.heap.bytes) (need : needsReplacement c.g.d.a)
    (h : Invariant c .count c.g.d.a.readByte s) :
    Reaches c s .count .allocate c.g.d.a.readByte := by
  obtain ⟨t,ht,_,rt,route⟩ := countBlock small h
  rw [if_neg (fun hs => ((staysIff c.g.d).mp hs) need)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ route trivial
end Quic.HistoryReserve.RVBody
