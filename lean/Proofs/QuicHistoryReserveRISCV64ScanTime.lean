import Proofs.QuicHistoryReserveTime
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Count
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

theorem run164 {data : Bytes} {x : Address} (P : Prop) [Decidable P] (h : At c data 164 s)
    (left : s.regs.get? .x22 = some x) (eq : x = 0 ↔ P) :
    let pc := if P then 182 else 168
    let q := phase c s 168
    let t := setReg (if P then phase c q 182 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 164 []] t ∧ At c data pc t := by
  let q := phase c s 168
  have f := h.1.phaseAt 168
  have a : q.regs.get? .x22 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have rd : (rX_bits (.Regidx 22)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x22 _ a]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 164) (t := phase c q 182) 55 (by decide) rfl
      (by decide) h.2 h.1.stable 168 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 182).atPC 182⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 164) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 164 + sign_extend (m := 64) (18 : BitVec 13) =
          Offset c.g.d.b.entry 182 := by
        change c.g.d.b.entry + 164#64 + (18#64) = c.g.d.b.entry + 182#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 182) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (18) (.Regidx 0) (.Regidx 22) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 164) (t := q) 55 (by decide) rfl
      (by decide) h.2 h.1.stable 168 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 168⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (18) (.Regidx 0) (.Regidx 22) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_false]
      all_goals rfl

theorem run168 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 168 s) (ptr : s.regs.get? .x23 = some p)
    (eq : Offset p 8 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 172) .x5 (word data i)) .PC (Offset c.g.d.b.entry 172)
    Route c s [cpu c.g.d.key 168 [(.read,Offset p 8,8)]] t ∧ At c data 172 t := by
  let q := phase c s 172
  have ready := h.1.phaseAt 172
  have access : canRead c.g.d.b (Offset p 8) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x23 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 23)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x23 _ get]
  have ea : p + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 168) (t := setReg (phase c s 172) .x5 (word data i)) 56 (by decide) rfl
    (by decide) h.2 h.1.stable 172 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 8 (.Regidx 23) (.Regidx 5) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x5 (word data i) (by simp [scratch]) (by decide)).atPC 172

theorem run172 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 172 s)
    (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x30 = some y) (eq : y.toNat ≤ x.toNat ↔ P) :
    let pc := if P then 182 else 176
    let q := phase c s 176
    let t := setReg (if P then phase c q 182 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 172 []] t ∧ At c data pc t := by
  let q := phase c s 176
  have f := h.1.phaseAt 176
  have a : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x30 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ a]
  have rd' : (rX_bits (.Regidx 30)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x30 _ b]
  have ge : zopz0zKzJ_u x y = true ↔ P := by
    rw [← eq];simp [zopz0zKzJ_u,Sail.BitVec.toNatInt] <;> omega
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 172) (t := phase c q 182) 57 (by decide) rfl
      (by decide) h.2 h.1.stable 176 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 182).atPC 182⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 172) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 172 + sign_extend (m := 64) (10 : BitVec 13) =
          Offset c.g.d.b.entry 182 := by
        change c.g.d.b.entry + 172#64 + (10#64) = c.g.d.b.entry + 182#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 182) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (10) (.Regidx 30) (.Regidx 5) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',ge.mpr ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 172) (t := q) 57 (by decide) rfl
      (by decide) h.2 h.1.stable 176 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 176⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (10) (.Regidx 30) (.Regidx 5) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',Bool.eq_false_iff.mpr (mt ge.mp ok),Bool.false_eq_true,if_false]
      all_goals rfl

variable {i low : Nat}

theorem testEnd (hi : i ≤ c.g.d.a.history.entries.length)
    (h : Invariant c (.history low i) c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte (if i = c.g.d.a.history.entries.length then 182 else 168) t ∧
      Registers c t (.history low i) ∧ Route c s (events c.g.d.key .endHistory) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  have hs : At c c.g.d.a.readByte 164 s := ⟨ready,pc⟩
  obtain ⟨p,hp⟩ := run164 (i = c.g.d.a.history.entries.length) hs r₆ (noTimes c.g.d hi)
  refine ⟨_,hp,?_,p⟩
  by_cases ok : i = c.g.d.a.history.entries.length <;>
    simp (config := {decide := true}) [Registers,ok,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,src,lo]

theorem endHistory (hit : Registered.cutoff c.g.d.a.ring = some low)
    (skip : (geometry c.g.d.l).skipped = c.g.d.a.history.entries.length)
    (h : Invariant c (.history low c.g.d.a.history.entries.length) c.g.d.a.readByte s) :
    Reaches c s .endHistory .count c.g.d.a.readByte := by
  obtain ⟨t,ht,regs,route⟩ := testEnd (Nat.le_refl _) h
  rw [if_pos rfl] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,_⟩ := regs
  obtain ⟨cnt,ptr⟩ := timeStop c.g.d hit skip
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆.trans (congrArg some cnt),src.trans (congrArg some ptr)⟩ route trivial

theorem testTime (hi : i < c.g.d.a.history.entries.length) (small : low < 2^64)
    (h : Invariant c (.history low i) c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte (if low ≤ c.g.d.a.history.entries[i].time then 182 else 176) t ∧
      Registers c t (.history low i) ∧ Route c s (events c.g.d.key (.cutoff i)) t := by
  obtain ⟨b,hb,regs,first⟩ := testEnd (Nat.le_of_lt hi) h
  rw [if_neg (Nat.ne_of_lt hi)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  obtain ⟨p,hp⟩ := run168 hb src (offPlus _ _ 8) (timeSpan c.g.d hi)
  obtain ⟨q,hq⟩ := run172 (low ≤ c.g.d.a.history.entries[i].time) hp
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,lo]) (timeTest c.g.d hi small)
  refine ⟨_,hq,?_,Route.append first (p.cons q)⟩
  by_cases ok : low ≤ c.g.d.a.history.entries[i].time <;>
    simp (config := {decide := true}) [Registers,ok,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,src,lo]

theorem atCutoff (hit : Registered.cutoff c.g.d.a.ring = some low) (hi : i < c.g.d.a.history.entries.length)
    (ge : low ≤ c.g.d.a.history.entries[i].time) (small : low < 2^64) (skip : (geometry c.g.d.l).skipped = i)
    (h : Invariant c (.history low i) c.g.d.a.readByte s) :
    Reaches c s (.cutoff i) .count c.g.d.a.readByte := by
  obtain ⟨t,ht,regs,route⟩ := testTime hi small h
  rw [if_pos ge] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,_⟩ := regs
  obtain ⟨cnt,ptr⟩ := timeStop c.g.d hit skip
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆.trans (congrArg some cnt),src.trans (congrArg some ptr)⟩ route trivial
end Quic.HistoryReserve.RVBody
