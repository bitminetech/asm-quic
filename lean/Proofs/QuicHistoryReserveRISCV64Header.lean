import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Answer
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

theorem loadOrder (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (rs rd : regidx) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (scope : canRead c.g.d.b (pointer+sign_extend (m := 64) imm) 4)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 4 = 0)
    (dest : (wX_bits rd ((mappedBytes (mapping c.g s) (pointer+sign_extend (m := 64) imm) 4).zeroExtend 64)).run s =
      .ok () t) :
    (execute_LOAD imm rs rd true 4).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨translate, data, unmasked, _⟩ := c.loaded.loads s st _ 4 scope
  have ram : OrdinaryRead (mapping c.g s) s (pointer+sign_extend (m := 64) imm) 4 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := c.loaded.translation s st
  have user := (c.loaded.live s st).1
  have access := registerWidth4Read rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : BitVec 32, extend_value true v = v.zeroExtend 64 from fun _ => rfl]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]

theorem run214 {data : Bytes} {x : Address} (h : At c data 214 s)
    (ptr : s.regs.get? .x10 = some x) :
    let t := setReg (setReg (phase c s 216) .x24 x) .PC (Offset c.g.d.b.entry 216)
    Route c s [cpu c.g.d.key 214 []] t ∧ At c data 216 t := by
  let q := phase c s 216
  have get : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 10)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ get]
  refine ⟨tick (c := c) (i := 214) (t := setReg q .x24 x) 73 (by decide) rfl
    (by decide) h.2 h.1.stable 216 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 10) (.Regidx 0) (.Regidx 24) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 216).set .x24 x (by simp [scratch,saved]) (by decide)).atPC 216

variable {base want order : Nat}

def headerEvents (k : Public) (base : Nat) :=
  [cpu k 214 [],
           cpu k 216 [],
           cpu k 220 [(.read,(Offset k.b.state (k.g.heap.start + base)),4)]]

def capacityEvents (k : Public) :=
  [cpu k 224 [],
           cpu k 226 [],
           cpu k 230 [],
           cpu k 232 [],
           cpu k 234 []]

def Header (c : Call) (s : RAMMachine) (want : Nat) :=
  s.regs.get? .x25 = some (c.g.d.b.state) ∧
  s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)) ∧
  s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)) ∧
  s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)) ∧
  s.regs.get? .x24 = some (answer c.g.d) ∧
  s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source)) ∧
  s.regs.get? .x6 = some (BitVec.ofNat 64 want)

theorem readHeader (ok : selection c.g.d.l.resources = some (want,order,base))
    (h : At c ((response c.g.d.a).after c.g.d.a.readByte) 214 s)
    (regs : Registers c s .allocated)
    (arg : s.regs.get? .x10 = some (answer c.g.d)) :
    ∃ t, At c ((response c.g.d.a).after c.g.d.a.readByte) 224 t ∧
      Header c t want ∧ Route c s (headerEvents c.g.d.key base) t := by
  obtain ⟨state,trailer,old,count,src,_⟩ := regs
  let idx := c.g.d.key.g.heap.start + base
  have fit : Span c.g.d idx 4 := answerSpan ok
  obtain ⟨p₁,h₁⟩ := run214 h arg
  let v := c.g.d.b.state + answer c.g.d
  let a := setReg (setReg (phase c s 216) .x24 (answer c.g.d)) .PC (Offset c.g.d.b.entry 216)
  let q := phase c a 220
  let b := setReg (setReg q .x5 v) .PC (Offset c.g.d.b.entry 220)
  have p₂ : Route c a [cpu c.g.d.key 216 []] b := by
    refine tick (c := c) (i := 216) (t := setReg q .x5 v) 74 (by decide) rfl (by decide) h₁.2 h₁.1.stable
      220 (by decide +kernel) _ rfl ?_ ?_ ?_
    · intro op hit;cases hit
    · have base : q.regs.get? .x25 = some c.g.d.b.state := by
        simp (config := {decide := true}) [q,a,phase,setReg,Quic.RISCV64.LinuxRAM.put,Std.ExtDHashMap.get?_insert,state]
      have val : q.regs.get? .x24 = some (answer c.g.d) := by
        simp (config := {decide := true}) [q,a,phase,setReg,Quic.RISCV64.LinuxRAM.put,Std.ExtDHashMap.get?_insert]
      have rd : (rX_bits (.Regidx 25)).run q = .ok c.g.d.b.state q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ base]
      have rd' : (rX_bits (.Regidx 24)).run q = .ok (answer c.g.d) q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x24 _ val]
      change (execute_RTYPE (.Regidx 24) (.Regidx 25) (.Regidx 5) .ADD).run q = _
      simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
      rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have hb : At c ((response c.g.d.a).after c.g.d.a.readByte) 220 b :=
    ((h₁.1.phaseAt 220).set .x5 v (by simp [scratch]) (by decide)).atPC 220
  let u := phase c b 224
  let t := setReg (setReg u .x6 (BitVec.ofNat 64 want)) .PC (Offset c.g.d.b.entry 224)
  have val : b.regs.get? .x5 = some v := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have access : canRead c.g.d.b (Offset c.g.d.b.state idx) 4 := by
    have a := fit.even (by decide)
    exact ⟨.inl rfl,by omega,.inl (fit.access (by decide))⟩
  have ea : v + sign_extend (m := 64) (-16 : BitVec 12) = Offset c.g.d.b.state idx := headerAddress ok
  have p₃ : Route c b [cpu c.g.d.key 220 [(.read,Offset c.g.d.b.state idx,4)]] t := by
    refine tick (c := c) (i := 220) (t := setReg u .x6 (BitVec.ofNat 64 want)) 75 (by decide) rfl
      (by decide) hb.2 hb.1.stable 224 (by decide +kernel) _ ?_ ?_ ?_ ?_
    · simp [observe,reg,val]
      exact ⟨rfl,rfl,by rw [BitVec.sub_eq_add_neg];exact ea⟩
    · intro op hit
      change op ∈ [(.read,Offset c.g.d.b.state idx,4)] at hit
      rw [List.mem_singleton] at hit
      subst op;exact access
    · have get : u.regs.get? .x5 = some v := (read_put_other _ _ _ _ (by decide)).trans val
      have rd : (rX_bits (.Regidx 5)).run u = .ok v u := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
      refine loadOrder c (hb.1.phaseAt 224).stable (-16) (.Regidx 5) (.Regidx 6) v rd
        (by rw [ea];exact access) (by rw [ea];exact access.2.1) ?_
      have read : (mappedBytes (mapping c.g u) (Offset c.g.d.b.state idx) 4).toNat = want :=
        (stateLoad (hb.1.phaseAt 224).view.state fit.fit (by decide)).trans (headerValue ok)
      rw [ea,← read,BitVec.ofNat_toNat];rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  refine ⟨t,((hb.1.phaseAt 224).set .x6 _ (by simp [scratch]) (by decide)).atPC 224,
    ?_,p₁.cons (p₂.cons p₃)⟩
  simp (config := {decide := true}) [Header,t,u,b,a,q,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,state,trailer,old,count,src]

end Quic.HistoryReserve.RVBody
