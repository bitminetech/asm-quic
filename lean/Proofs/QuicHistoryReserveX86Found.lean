import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86RingGate

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

attribute [local irreducible] word readLE

private theorem readStamp {i a : Nat} {data : Bytes} (span : Span c.d a 128)
    (h : At c data 163 s) (regs : Registers c s (.ring i)) (ptr : s.regs.r10 = Offset c.d.b.state a) :
    ∃ t, At c data 167 t ∧ Registers c t (.ring i) ∧
      t.regs.rdx = word data (a + 8) ∧
      Route c s [cpu c.d.key 163 4 (some (Offset (Offset c.d.b.state a) 8,8)) none] t := by
  obtain ⟨p,hp⟩ := loadAt .r10 .rdx 8 4 h 42 (by decide) rfl rfl
    (by change s.regs.r10+8 = _;rw [ptr];exact offPlus _ _ 8)
    (span.part 8 (by decide) (by decide)) rfl
  rw [← offPlus c.d.b.state a 8] at p
  exact ⟨_,hp,regs,rfl,p⟩

theorem found {i : Nat} (hi : i < c.d.a.ring.length) (yes : qualified c.d.a.ring[i] = true)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    Reaches c s (.ringFound i) (.history c.d.a.ring[i].time 0) c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := ringGate hi h
  rw [if_pos yes] at hb
  obtain ⟨a,ha,ra,val,p⟩ := readStamp (slotSpan c.d hi) hb regs regs.2.2.2.2.2.2.2.1
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_,_,_,src⟩ := ra
  obtain ⟨last,ht⟩ := jumpAt (yes := 199) 30 ha 43 (by decide) rfl rfl
    (by unfold Offset;bv_omega) (by decide)
  let t := {a with rip := Offset c.d.b.entry 199}
  have path : Route c s (events os c.d.key (.ringFound i)) t := .append first (p.cons last)
  have old : Offset c.d.b.state c.d.key.g.old = Offset c.d.b.state (c.d.key.g.old + 24*0) := by simp
  exact finishBlock (t := t) ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆,src.trans old,val.trans (foundTime c.d hi)⟩ path trivial

end Quic.HistoryReserve.X86_64
