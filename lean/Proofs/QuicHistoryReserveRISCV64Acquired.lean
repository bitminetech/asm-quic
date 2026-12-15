import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Capacity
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
open Quic.CloseTimer.RISCV64 (add_immediate)
set_option linter.unusedSimpArgs false

theorem run224 {data : Bytes} (h : At c data 224 s) :
    let t := setReg (setReg (phase c s 226) .x5 (1#64)) .PC (Offset c.g.d.b.entry 226)
    Route c s [cpu c.g.d.key 224 []] t ∧ At c data 226 t := by
  let q := phase c s 226
  refine ⟨tick (c := c) (i := 224) (t := setReg q .x5 (1#64)) 76 (by decide) rfl
    (by decide) h.2 h.1.stable 226 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 1 (.Regidx 0) (.Regidx 5) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 226).set .x5 (1#64) (by simp [scratch,saved]) (by decide)).atPC 226

theorem run230 {data : Bytes} {x : Address} (h : At c data 230 s)
    (ptr : s.regs.get? .x5 = some x) :
    let t := setReg (setReg (phase c s 232) .x5 (x+(-16))) .PC (Offset c.g.d.b.entry 232)
    Route c s [cpu c.g.d.key 230 []] t ∧ At c data 232 t := by
  let q := phase c s 232
  have get : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 230) (t := setReg q .x5 (x+(-16))) 78 (by decide) rfl
    (by decide) h.2 h.1.stable 232 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate (-16) (.Regidx 5) (.Regidx 5) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 232).set .x5 (x+(-16)) (by simp [scratch,saved]) (by decide)).atPC 232

theorem run232 {data : Bytes} (h : At c data 232 s) :
    let t := setReg (setReg (phase c s 234) .x6 (24#64)) .PC (Offset c.g.d.b.entry 234)
    Route c s [cpu c.g.d.key 232 []] t ∧ At c data 234 t := by
  let q := phase c s 234
  refine ⟨tick (c := c) (i := 232) (t := setReg q .x6 (24#64)) 79 (by decide) rfl
    (by decide) h.2 h.1.stable 234 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 24 (.Regidx 0) (.Regidx 6) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 234).set .x6 (24#64) (by simp [scratch,saved]) (by decide)).atPC 234

theorem run226 {data : Bytes} {n : Nat} (h : At c data 226 s)
    (left : s.regs.get? .x5 = some (1#64))
    (right : s.regs.get? .x6 = some (BitVec.ofNat 64 n)) :
    let t := setReg (setReg (phase c s 230) .x5 (powerWord n)) .PC (Offset c.g.d.b.entry 230)
    Route c s [cpu c.g.d.key 226 []] t ∧ At c data 230 t := by
  let q := phase c s 230
  have a : q.regs.get? .x5 = some (1#64) := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x6 = some (BitVec.ofNat 64 n) := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 5)).run q = .ok (1#64) q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ a]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok (BitVec.ofNat 64 n) q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ b]
  refine ⟨tick (c := c) (i := 226) (t := setReg q .x5 (powerWord n)) 77 (by decide) rfl
    (by decide) h.2 h.1.stable 230 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 5) .SLL).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 230).set .x5 (powerWord n) (by simp [scratch,saved]) (by decide)).atPC 230

theorem run234 {data : Bytes} {n : Nat} (h : At c data 234 s)
    (range : 6 ≤ n ∧ n ≤ 40) (left : s.regs.get? .x5 = some (powerWord n + (-16)))
    (right : s.regs.get? .x6 = some (24#64)) :
    let t := setReg (setReg (phase c s 238) .x21 (BitVec.ofNat 64 (payloadCapacity n))) .PC (Offset c.g.d.b.entry 238)
    Route c s [cpu c.g.d.key 234 []] t ∧ At c data 238 t := by
  let q := phase c s 238
  have a : q.regs.get? .x5 = some (powerWord n + (-16)) := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x6 = some (24#64) := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 5)).run q = .ok (powerWord n + (-16)) q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ a]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok (24#64) q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ b]
  refine ⟨tick (c := c) (i := 234) (t := setReg q .x21 (BitVec.ofNat 64 (payloadCapacity n))) 80 (by decide) rfl
    (by decide) h.2 h.1.stable 238 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact divCapacity range rd rd'
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 238).set .x21 (BitVec.ofNat 64 (payloadCapacity n)) (by simp [scratch,saved]) (by decide)).atPC 238

theorem computeCapacity {base want order : Nat} (ok : selection c.g.d.l.resources = some (want,order,base))
    {data : Bytes} (h : At c data 224 s) (regs : Header c s want) :
    ∃ t, Invariant c (.compare (payload (some (blockFor c.g.d.a base want))) (payloadCapacity want)) data t ∧
      Route c s (capacityEvents c.g.d.key) t := by
  obtain ⟨state,trailer,old,count,ptr,src,ord⟩ := regs
  have range := headerRange ok
  obtain ⟨p₁,h₁⟩ := run224 h
  obtain ⟨p₂,h₂⟩ := run226 (n := want) h₁
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ord])
  obtain ⟨p₃,h₃⟩ := run230 (x := powerWord want) h₂
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  obtain ⟨p₄,h₄⟩ := run232 h₃
  obtain ⟨p₅,h₅⟩ := run234 h₄ range
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert])
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  refine ⟨_,⟨h₅.1,h₅.2,?_⟩,p₁.cons (p₂.cons (p₃.cons (p₄.cons p₅)))⟩
  rw [replyWord ok] at ptr
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,state,trailer,old,count,ptr,src]

theorem acquiredBlock {base want order : Nat} (ok : selection c.g.d.l.resources = some (want,order,base))
    (h : Invariant c .allocated ((response c.g.d.a).after c.g.d.a.readByte) s) :
    Reaches c s .returned
      (.compare (payload (some (blockFor c.g.d.a base want))) (payloadCapacity want))
      ((response c.g.d.a).after c.g.d.a.readByte) := by
  obtain ⟨q,hq,regs,val,head⟩ := readReply h
  rw [if_neg (by rw [ok];simp)] at hq
  obtain ⟨u,hu,ru,mid⟩ := readHeader ok hq regs val
  obtain ⟨t,ht,last⟩ := computeCapacity ok hu ru
  have pick : c.g.d.key.pick = some (want,order,base) := (publicSelection c.g.d.l).trans ok
  have route : Route c s (events c.g.d.key .returned) t := by
    unfold events;rw [pick]
    have path := Route.append head (Route.append mid last)
    exact path
  exact finishBlock ht route trivial

end Quic.HistoryReserve.RVBody
