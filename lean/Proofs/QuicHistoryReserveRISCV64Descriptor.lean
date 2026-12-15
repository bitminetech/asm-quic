import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Pointers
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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run74 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 74 s) (ptr : s.regs.get? .x19 = some p)
    (eq : p = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 78) .x20 (word data i)) .PC (Offset c.g.d.b.entry 78)
    Route c s [cpu c.g.d.key 74 [(.read,p,8)]] t ∧ At c data 78 t := by
  let q := phase c s 78
  have ready := h.1.phaseAt 78
  have access : canRead c.g.d.b (p) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x19 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 19)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ get]
  have ea : p + sign_extend (m := 64) (0 : BitVec 12) = Offset c.g.d.b.state i := by
    change p + 0#64 = _;rw [BitVec.add_zero];exact eq
  refine ⟨tick (c := c) (i := 74) (t := setReg (phase c s 78) .x20 (word data i)) 28 (by decide) rfl
    (by decide) h.2 h.1.stable 78 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,p,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 0 (.Regidx 19) (.Regidx 20) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x20 (word data i) (by simp [scratch,saved]) (by decide)).atPC 78

theorem run78 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 78 s) (ptr : s.regs.get? .x19 = some p)
    (eq : Offset p 8 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 82) .x21 (word data i)) .PC (Offset c.g.d.b.entry 82)
    Route c s [cpu c.g.d.key 78 [(.read,Offset p 8,8)]] t ∧ At c data 82 t := by
  let q := phase c s 82
  have ready := h.1.phaseAt 82
  have access : canRead c.g.d.b (Offset p 8) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x19 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 19)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ get]
  have ea : p + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 78) (t := setReg (phase c s 82) .x21 (word data i)) 29 (by decide) rfl
    (by decide) h.2 h.1.stable 82 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 8 (.Regidx 19) (.Regidx 21) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x21 (word data i) (by simp [scratch,saved]) (by decide)).atPC 82

theorem run82 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 82 s) (ptr : s.regs.get? .x19 = some p)
    (eq : Offset p 16 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 86) .x22 (word data i)) .PC (Offset c.g.d.b.entry 86)
    Route c s [cpu c.g.d.key 82 [(.read,Offset p 16,8)]] t ∧ At c data 86 t := by
  let q := phase c s 86
  have ready := h.1.phaseAt 86
  have access : canRead c.g.d.b (Offset p 16) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x19 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 19)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ get]
  have ea : p + sign_extend (m := 64) (16 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 82) (t := setReg (phase c s 86) .x22 (word data i)) 30 (by decide) rfl
    (by decide) h.2 h.1.stable 86 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 16 (.Regidx 19) (.Regidx 22) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x22 (word data i) (by simp [scratch,saved]) (by decide)).atPC 86

def descriptorEvents (k : Public) :=
  [cpu k 74 [(.read,(Offset k.b.state k.g.trailer),8)],
       cpu k 78 [(.read,(Offset (Offset k.b.state k.g.trailer) 8),8)],
       cpu k 82 [(.read,(Offset (Offset k.b.state k.g.trailer) 16),8)]]

theorem readDescriptor (h : At c c.g.d.a.readByte 74 s) (regs : Pointers c s) :
    ∃ t, At c c.g.d.a.readByte 86 t ∧ Registers c t .pressure ∧
      Route c s (descriptorEvents c.g.d.key) t := by
  obtain ⟨state,slots,conn,sent,ptr⟩ := regs
  have span := trailerSpan c.g.d
  obtain ⟨p,hp⟩ := run74 h ptr rfl (span.take (by decide))
  obtain ⟨q,hq⟩ := run78 hp (p := Offset c.g.d.b.state c.g.d.key.g.trailer)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ptr]) (offPlus _ _ 8) (span.part 8 (by decide) (by decide))
  obtain ⟨r,hr⟩ := run82 hq (p := Offset c.g.d.b.state c.g.d.key.g.trailer)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ptr]) (offPlus _ _ 16) (span.part 16 (by decide) (by decide))
  refine ⟨_,hr,?_,p.cons (q.cons r)⟩
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,state,slots,conn,sent,ptr,trailerOld,trailerCapacity,trailerLength]
end Quic.HistoryReserve.RVBody
