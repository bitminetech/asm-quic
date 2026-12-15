import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Choose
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
open HeapAlloc (Write)
set_option linter.unusedSimpArgs false

theorem run284 {data : Bytes} {i : Nat} {p x : Address}
    (h : At c data 284 s) (ptr : s.regs.get? .x19 = some p)
    (src : s.regs.get? .x24 = some x)
    (eq : p = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (ramPut c (phase c s 288) i x) .PC (Offset c.g.d.b.entry 288)
    Route c s [cpu c.g.d.key 284 [(.write,p,8)]] t ∧ At c ((Write.mk i 8 x.toNat).apply data) 288 t := by
  let q := phase c s 288
  have ready := h.1.phaseAt 288
  have access : canWrite c.g.d.b (p) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x19 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 19)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ get]
  have get' : q.regs.get? .x24 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 24)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x24 _ get']
  have ea : p + sign_extend (m := 64) (0 : BitVec 12) = Offset c.g.d.b.state i := by
    change p + 0#64 = _;rw [BitVec.add_zero];exact eq
  refine ⟨tick (c := c) (i := 284) (t := ramPut c (phase c s 288) i x) 95 (by decide) rfl
    (by decide) h.2 h.1.stable 288 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,p,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact storeRam ready 0 (.Regidx 19) (.Regidx 24) p x rd value ea fit
  · exact read_put _ _ _
  · exact (ready.store fit x).atPC 288

theorem run288 {data : Bytes} {i : Nat} {p x : Address}
    (h : At c data 288 s) (ptr : s.regs.get? .x19 = some p)
    (src : s.regs.get? .x21 = some x)
    (eq : Offset p 8 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (ramPut c (phase c s 292) i x) .PC (Offset c.g.d.b.entry 292)
    Route c s [cpu c.g.d.key 288 [(.write,Offset p 8,8)]] t ∧ At c ((Write.mk i 8 x.toNat).apply data) 292 t := by
  let q := phase c s 292
  have ready := h.1.phaseAt 292
  have access : canWrite c.g.d.b (Offset p 8) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x19 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 19)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ get]
  have get' : q.regs.get? .x21 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 21)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x21 _ get']
  have ea : p + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 288) (t := ramPut c (phase c s 292) i x) 96 (by decide) rfl
    (by decide) h.2 h.1.stable 292 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset p 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact storeRam ready 8 (.Regidx 19) (.Regidx 21) p x rd value ea fit
  · exact read_put _ _ _
  · exact (ready.store fit x).atPC 292

theorem run292 {data : Bytes} {i : Nat} {p x : Address}
    (h : At c data 292 s) (ptr : s.regs.get? .x19 = some p)
    (src : s.regs.get? .x22 = some x)
    (eq : Offset p 16 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (ramPut c (phase c s 296) i x) .PC (Offset c.g.d.b.entry 296)
    Route c s [cpu c.g.d.key 292 [(.write,Offset p 16,8)]] t ∧ At c ((Write.mk i 8 x.toNat).apply data) 296 t := by
  let q := phase c s 296
  have ready := h.1.phaseAt 296
  have access : canWrite c.g.d.b (Offset p 16) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x19 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 19)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ get]
  have get' : q.regs.get? .x22 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 22)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x22 _ get']
  have ea : p + sign_extend (m := 64) (16 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 292) (t := ramPut c (phase c s 296) i x) 97 (by decide) rfl
    (by decide) h.2 h.1.stable 296 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset p 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact storeRam ready 16 (.Regidx 19) (.Regidx 22) p x rd value ea fit
  · exact read_put _ _ _
  · exact (ready.store fit x).atPC 296

variable {data : Bytes} {dest cap : Nat}

theorem publishBlock (hd : dest < 2^64) (hc : cap < 2^64)
    (h : Invariant c (.publishing dest cap) data s) :
    Reaches c s .publish (if dest = payload c.g.d.a.historyBlock then .success else .release)
      (publish data (descriptor c.g.d.a c.g.d.l.cap) dest cap (retained c.g.d.a).length) := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨base,ptr,old,count,value,size⟩ := regs
  let b := c.g.d.key.g.trailer
  have fit : Span c.g.d b 24 := trailerSpan c.g.d
  have hs : At c data 284 s := ⟨ready,pc⟩
  have de : (BitVec.ofNat 64 dest).toNat = dest := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hd]
  have ce : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc]
  have ne : (BitVec.ofNat 64 c.g.d.key.g.count).toNat = (retained c.g.d.a).length := by
    rw [show c.g.d.key.g.count = _ from (scanCount c.g.d.l).1,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (countBound c.g.d.l)]
  obtain ⟨p₁,h₁⟩ := run284 hs ptr value rfl (fit.take (by decide))
  obtain ⟨p₂,h₂⟩ := run288 h₁ (p := Offset c.g.d.b.state b) (x := BitVec.ofNat 64 cap)
    (by simp (config := {decide := true}) [b,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,ptr])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,size])
    (offPlus _ _ 8) (fit.part 8 (by decide) (by decide))
  obtain ⟨p₃,h₃⟩ := run292 h₂ (p := Offset c.g.d.b.state b) (x := BitVec.ofNat 64 c.g.d.key.g.count)
    (by simp (config := {decide := true}) [b,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,ptr])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,count])
    (offPlus _ _ 16) (fit.part 16 (by decide) (by decide))
  obtain ⟨p₄,ht⟩ := run296 (dest = payload c.g.d.a.historyBlock) h₃
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,old])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,value]) (oldWord c.g.d hd)
  rw [de,ce,ne] at ht
  have route := p₁.cons (p₂.cons (p₃.cons p₄))
  refine finishBlock ?_ (by exact route) trivial
  split
  next same =>
    simp only [if_pos same] at ht ⊢
    exact ⟨ht.1,ht.2,trivial⟩
  next diff =>
    simp only [if_neg diff] at ht ⊢
    refine ⟨ht.1,ht.2,?_⟩
    simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ramRegs,base,old,diff]

end Quic.HistoryReserve.RVBody
