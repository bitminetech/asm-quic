import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Wrap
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

theorem nextSlot {i : Nat} (hi : i < c.g.d.a.ring.length) (skip : qualified c.g.d.a.ring[i] = false)
    (h : Invariant c (.ring i) c.g.d.a.readByte s) :
    Reaches c s (.ringNext i) (.ring (i+1)) c.g.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := ringGate hi h
  rw [if_neg (by rw [skip];decide)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := regs
  obtain ⟨p,hp⟩ := run146 hb ptr
  obtain ⟨q,hq⟩ := run150 (c.g.d.key.g.slot i + 128 = c.g.d.key.g.trailer) hp
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₃]) (slotWrap c.g.d hi)
  have decr : BitVec.ofNat 64 (c.g.d.key.g.ring.length - i) + 18446744073709551615#64 =
      BitVec.ofNat 64 (c.g.d.key.g.ring.length-(i+1)) := by
    rw [← slotDec c.g.d hi];bv_omega
  have step := slotStep c.g.d hi
  by_cases hit : c.g.d.key.g.slot i + 128 = c.g.d.key.g.trailer
  · simp only [if_pos hit] at q hq
    rw [if_pos hit] at step
    obtain ⟨wrap,hw⟩ := run154 hq (x := Offset c.g.d.b.state c.g.d.key.g.sent)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,base])
    obtain ⟨dec,hd⟩ := run156 hw (x := BitVec.ofNat 64 (c.g.d.key.g.ring.length - i))
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,cnt])
    obtain ⟨last,ht⟩ := run158 hd
    have path := Route.append first (p.cons (q.cons (wrap.cons (dec.cons last))))
    refine ⟨_,⟨ht.1,ht.2,?_⟩,?_,eventLimit trivial⟩
    · have now := step
      simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,base,src,decr,← now]
    · simp only [events,if_pos hit]
      exact path
  · simp only [if_neg hit] at q hq
    rw [if_neg hit] at step
    obtain ⟨dec,hd⟩ := run156 hq (x := BitVec.ofNat 64 (c.g.d.key.g.ring.length - i))
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,cnt])
    obtain ⟨last,ht⟩ := run158 hd
    have path := Route.append first (p.cons (q.cons (dec.cons last)))
    refine ⟨_,⟨ht.1,ht.2,?_⟩,?_,eventLimit trivial⟩
    · have now := step
      change Offset c.g.d.b.state (c.g.d.key.g.slot i) + 128#64 = _ at now
      simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,base,src,decr,← now]
    · simp only [events,if_neg hit]
      exact path
end Quic.HistoryReserve.RVBody
