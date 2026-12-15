import Proofs.QuicHistoryReserveReply
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64AllocBlock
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
set_option linter.unusedSimpArgs false

theorem run212 {data : Bytes} {x : Address} (P : Prop) [Decidable P] (h : At c data 212 s)
    (left : s.regs.get? .x10 = some x) (eq : x = 0 ↔ P) :
    let pc := if P then 316 else 214
    let q := phase c s 214
    let t := setReg (if P then phase c q 316 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 212 []] t ∧ At c data pc t := by
  let q := phase c s 214
  have f := h.1.phaseAt 214
  have a : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have rd : (rX_bits (.Regidx 10)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ a]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 212) (t := phase c q 316) 72 (by decide) rfl
      (by decide) h.2 h.1.stable 214 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 316).atPC 316⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 212) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 212 + sign_extend (m := 64) (104 : BitVec 13) =
          Offset c.g.d.b.entry 316 := by
        change c.g.d.b.entry + 212#64 + (104#64) = c.g.d.b.entry + 316#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 316) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (104) (.Regidx 0) (.Regidx 10) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 212) (t := q) 72 (by decide) rfl
      (by decide) h.2 h.1.stable 214 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 214⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (104) (.Regidx 0) (.Regidx 10) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_false]
      all_goals rfl

def replyEvents (k : Public) :=
  [cpu k 210 [(.read,(Offset (frame k.b).base 120),8)],
                 cpu k 212 []]

theorem readReply {data : Bytes} (h : Invariant c .allocated data s) :
    ∃ t, At c data (if selection c.g.d.l.resources = none then 316 else 214) t ∧
      Registers c t .allocated ∧ t.regs.get? .x10 = some (answer c.g.d) ∧ Route c s (replyEvents c.g.d.key) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,ptr⟩ := regs
  let q := phase c s 212
  let x := answer c.g.d
  let a := setReg (setReg q .x10 x) .PC (Offset c.g.d.b.entry 212)
  have first : Route c s [cpu c.g.d.key 210 [(.read,Offset (frame c.g.d.b).base 120,8)]] a := by
    refine tick (c := c) (i := 210) (t := setReg q .x10 x) 71 (by decide) rfl (by decide)
      pc ready.stable 212 (by decide +kernel) _ ?_ ?_ ?_ ?_
    · simp [observe,reg,ready.sp,Offset];exact ⟨rfl,rfl⟩
    · intro op hit
      change op ∈ [(.read,Offset (frame c.g.d.b).base 120,8)] at hit
      rw [List.mem_singleton] at hit
      subst op
      exact ⟨.inr rfl,(answerSlot .linuxRV).even c.g.d,.inr (.inr ((answerSlot .linuxRV).within c.g.d))⟩
    · have get : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans ready.sp
      have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
      have fit := answerSlot .linuxRV
      refine loadWord c (ready.phaseAt 212).stable 120 (.Regidx 2) (.Regidx 10) _ rd
        ⟨.inr rfl,fit.even c.g.d,.inr (.inr (fit.within c.g.d))⟩ (fit.even c.g.d) ?_
      have read : mappedBytes (mapping c.g q) c.g.d.allocBuffers.payload 8 = x := by
        apply BitVec.eq_of_toNat_eq
        rw [← readView c q _ 8 (answerValid c.g.d),show mappedBytesView c.g.physical q =
          mappedBytesView c.g.physical s from rfl,ptr]
        exact (Nat.mod_eq_of_lt (responseFits c.g.d.l)).symm
      change (wX_bits (.Regidx 10) (mappedBytes (mapping c.g q) c.g.d.allocBuffers.payload 8)).run q = _
      rw [read];rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ha : At c data 212 a :=
    ((ready.phaseAt 212).set .x10 x (by simp [scratch]) (by decide)).atPC 212
  obtain ⟨last,ht⟩ := run212 (selection c.g.d.l.resources = none) ha
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (answerZero c.g.d)
  refine ⟨_,ht,?_,?_,first.cons last⟩
  all_goals
    by_cases no : selection c.g.d.l.resources = none <;>
      simp (config := {decide := true}) [Registers,no,a,q,x,phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,ptr]
  all_goals exact ptr

theorem missed (no : selection c.g.d.l.resources = none)
    (h : Invariant c .allocated ((response c.g.d.a).after c.g.d.a.readByte) s) :
    Reaches c s .returned .failure c.g.d.a.readByte := by
  obtain ⟨t,ht,_,_,path⟩ := readReply h
  rw [if_pos no,noChange no] at ht
  have pick : c.g.d.key.pick = none := (publicSelection c.g.d.l).trans no
  have route : Route c s (events c.g.d.key .returned) t := by
    unfold events;rw [pick];exact path
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ route trivial

end Quic.HistoryReserve.RVBody
