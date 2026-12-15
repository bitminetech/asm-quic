import Proofs.QuicHistoryReserveGuard
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Init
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

theorem run36 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 36 s) (ptr : s.regs.get? .x25 = some p)
    (eq : Offset p 952 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 40) .x5 (word data i)) .PC (Offset c.g.d.b.entry 40)
    Route c s [cpu c.g.d.key 36 [(.read,Offset p 952,8)]] t ∧ At c data 40 t := by
  let q := phase c s 40
  have ready := h.1.phaseAt 40
  have access : canRead c.g.d.b (Offset p 952) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x25 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 25)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ get]
  have ea : p + sign_extend (m := 64) (952 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 36) (t := setReg (phase c s 40) .x5 (word data i)) 17 (by decide) rfl
    (by decide) h.2 h.1.stable 40 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 952,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 952 (.Regidx 25) (.Regidx 5) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x5 (word data i) (by simp [scratch]) (by decide)).atPC 40

theorem run40 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 40 s)
    (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x9 = some y) (eq : x.toNat < y.toNat ↔ P) :
    let pc := if P then 316 else 44
    let q := phase c s 44
    let t := setReg (if P then phase c q 316 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 40 []] t ∧ At c data pc t := by
  let q := phase c s 44
  have f := h.1.phaseAt 44
  have a : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x9 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ a]
  have rd' : (rX_bits (.Regidx 9)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x9 _ b]
  have ge : zopz0zI_u x y = true ↔ P := by
    rw [← eq];simp [zopz0zI_u,Sail.BitVec.toNatInt] <;> omega
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 40) (t := phase c q 316) 18 (by decide) rfl
      (by decide) h.2 h.1.stable 44 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 316).atPC 316⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 40) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 40 + sign_extend (m := 64) (276 : BitVec 13) =
          Offset c.g.d.b.entry 316 := by
        change c.g.d.b.entry + 40#64 + (276#64) = c.g.d.b.entry + 316#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 316) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (276) (.Regidx 9) (.Regidx 5) .BLTU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',ge.mpr ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 40) (t := q) 18 (by decide) rfl
      (by decide) h.2 h.1.stable 44 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 44⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (276) (.Regidx 9) (.Regidx 5) .BLTU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',Bool.eq_false_iff.mpr (mt ge.mp ok),Bool.false_eq_true,if_false]
      all_goals rfl

theorem heapGuard (h : Invariant c .nonzero c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte (if c.g.d.a.heap.bytes < c.g.d.a.requestSlots then 316 else 44) t ∧
      Registers c t .bounded ∧ Route c s (events c.g.d.key .heapSize) t := by
  obtain ⟨ready,pc,state,slots,req⟩ := h
  have hs : At c c.g.d.a.readByte 36 s := ⟨ready,pc⟩
  obtain ⟨p,hp⟩ := run36 hs state rfl (heapSpan c.g.d)
  obtain ⟨q,hq⟩ := run40 (c.g.d.a.heap.bytes < c.g.d.a.requestSlots) hp
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,slots]) (oversized c.g.d (slotLimit c.loaded.entry))
  refine ⟨_,hq,?_,p.cons q⟩
  by_cases ok : c.g.d.a.heap.bytes < c.g.d.a.requestSlots <;>
    simp (config := {decide := true}) [Registers,ok,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,state,slots,req]

theorem large (big : c.g.d.a.heap.bytes < c.g.d.a.requestSlots)
    (h : Invariant c .nonzero c.g.d.a.readByte s) :
    Reaches c s .heapSize .failure c.g.d.a.readByte := by
  obtain ⟨t,ht,_,path⟩ := heapGuard h
  rw [if_pos big] at ht
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ path trivial

theorem bounded (small : c.g.d.a.requestSlots ≤ c.g.d.a.heap.bytes)
    (h : Invariant c .nonzero c.g.d.a.readByte s) :
    Reaches c s .heapSize .bounded c.g.d.a.readByte := by
  obtain ⟨t,ht,rt,path⟩ := heapGuard h
  rw [if_neg (Nat.not_lt.mpr small)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial
end Quic.HistoryReserve.RVBody
