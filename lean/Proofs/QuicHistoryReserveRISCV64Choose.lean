import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Compare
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

variable {data : Bytes} {dest cap : Nat}

theorem compareBlock (plan : CopyPlan c.g.d.a data dest)
    (h : Invariant c (.compare dest cap) data s) :
    ∃ t, At c data (if dest = Registered.saved c.g.d.l then 284 else 246) t ∧
      Registers c t (.setup dest cap) ∧ Route c s (events c.g.d.key .compare) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src⟩ := regs
  let v := Offset c.g.d.b.state dest
  let q := phase c s 242
  let a := setReg q .x5 v
  let b := setReg a .PC (Offset c.g.d.b.entry 242)
  have first : Route c s [cpu c.g.d.key 238 []] b := by
    refine tick (c := c) (i := 238) (t := a) 81 (by decide) rfl (by decide) pc ready.stable
      242 (by decide +kernel) _ rfl ?_ ?_ ?_
    · intro op hit;cases hit
    · have base : q.regs.get? .x25 = some c.g.d.b.state := (read_put_other _ _ _ _ (by decide)).trans r₁
      have val : q.regs.get? .x24 = some (BitVec.ofNat 64 dest) := (read_put_other _ _ _ _ (by decide)).trans r₅
      have rd : (rX_bits (.Regidx 25)).run q = .ok c.g.d.b.state q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ base]
      have rd' : (rX_bits (.Regidx 24)).run q = .ok (BitVec.ofNat 64 dest) q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x24 _ val]
      change (execute_RTYPE (.Regidx 24) (.Regidx 25) (.Regidx 5) .ADD).run q = _
      simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
      rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have hb : At c data 242 b :=
    ((ready.phaseAt 242).set .x5 v (by simp [scratch]) (by decide)).atPC 242
  obtain ⟨p,hp⟩ := run242 (dest = Registered.saved c.g.d.l) hb
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [b,a,q,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,src]) (pointerEq plan)
  refine ⟨_,hp,?_,first.cons p⟩
  by_cases eq : dest = Registered.saved c.g.d.l <;>
    simp (config := {decide := true}) [Registers,eq,b,a,q,v,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,src]

theorem skipCopy (plan : CopyPlan c.g.d.a data dest) (same : dest = Registered.saved c.g.d.l)
    (h : Invariant c (.compare dest cap) data s) :
    Reaches c s .compare (.publishing dest cap) (compact c.g.d.a data dest) := by
  obtain ⟨t,ht,rt,path⟩ := compareBlock plan h
  rw [if_pos same] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_⟩ := rt
  rw [skipCompact plan same]
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆⟩ path trivial

theorem needCopy (plan : CopyPlan c.g.d.a data dest) (ne : dest ≠ Registered.saved c.g.d.l)
    (h : Invariant c (.compare dest cap) data s) :
    Reaches c s .compare (.setup dest cap) data := by
  obtain ⟨t,ht,rt,path⟩ := compareBlock plan h
  rw [if_neg ne] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial

end Quic.HistoryReserve.RVBody
