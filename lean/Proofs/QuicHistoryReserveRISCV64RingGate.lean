import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64RingBits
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

def ringEvents (k : Public) (i : Nat) :=
  [cpu k 118 [],
       cpu k 122 [(.read,(Offset (Offset k.b.state (k.g.slot i)) 16),8)],
       cpu k 126 [],
       cpu k 130 [],
       cpu k 134 [],
       cpu k 136 []]

theorem ringGate {i : Nat} (hi : i < c.g.d.a.ring.length)
    (h : Invariant c (.ring i) c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte (if qualified c.g.d.a.ring[i] = true then 140 else 146) t ∧
      Registers c t (.ring i) ∧ Route c s (ringEvents c.g.d.key i) t := by
  obtain ⟨b,hb,regs,first⟩ := testRing (Nat.le_of_lt hi) h
  rw [if_neg (Nat.ne_of_lt hi)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := regs
  have span := (slotSpan c.g.d hi).part (w := 8) 16 (by decide) (by decide)
  obtain ⟨p,hp⟩ := run122 hb ptr (offPlus _ _ 16) span
  obtain ⟨q,hq⟩ := run126 hp (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  obtain ⟨u,hu⟩ := run130 hq (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  obtain ⟨v,hv⟩ := run134 hu
  obtain ⟨last,ht⟩ := run136 (qualified c.g.d.a.ring[i] = true) hv
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,bothBits])
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) (slotTest c.g.d hi)
  refine ⟨_,ht,?_,Route.append first (p.cons (q.cons (u.cons (v.cons last))))⟩
  by_cases ok : qualified c.g.d.a.ring[i] = true <;>
    simp (config := {decide := true}) [Registers,ok,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src]
end Quic.HistoryReserve.RVBody
