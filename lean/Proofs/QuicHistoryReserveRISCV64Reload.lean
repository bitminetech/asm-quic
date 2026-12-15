import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Restore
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

def reloadEvents (k : Public) :=
  [cpu k 318 [(.read,(frame k.b).base,8)],
       cpu k 320 [(.read,(Offset (frame k.b).base 8),8)],
       cpu k 322 [(.read,(Offset (frame k.b).base 16),8)],
       cpu k 324 [(.read,(Offset (frame k.b).base 24),8)],
       cpu k 326 [(.read,(Offset (frame k.b).base 32),8)],
       cpu k 328 [(.read,(Offset (frame k.b).base 40),8)],
       cpu k 330 [(.read,(Offset (frame k.b).base 48),8)],
       cpu k 332 [(.read,(Offset (frame k.b).base 56),8)],
       cpu k 334 [(.read,(Offset (frame k.b).base 64),8)],
       cpu k 336 [(.read,(Offset (frame k.b).base 72),8)],
       cpu k 338 [(.read,(Offset (frame k.b).base 80),8)],
       cpu k 340 [(.read,(Offset (frame k.b).base 88),8)],
       cpu k 342 [(.read,(Offset (frame k.b).base 96),8)]]

def Restored (c : Call) (s : RAMMachine) :=
  ∀ r ∈ saved, r ≠ .x2 → s.regs.get? r = c.g.s.regs.get? r

theorem reload {data : Bytes} (h0 : At c data 318 s) :
    ∃ t, At c data 344 t ∧ Restored c t ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      Route c s (reloadEvents c.g.d.key) t := by
  obtain ⟨p1,h1⟩ := run318 h0
  obtain ⟨p2,h2⟩ := run320 h1
  obtain ⟨p3,h3⟩ := run322 h2
  obtain ⟨p4,h4⟩ := run324 h3
  obtain ⟨p5,h5⟩ := run326 h4
  obtain ⟨p6,h6⟩ := run328 h5
  obtain ⟨p7,h7⟩ := run330 h6
  obtain ⟨p8,h8⟩ := run332 h7
  obtain ⟨p9,h9⟩ := run334 h8
  obtain ⟨p10,h10⟩ := run336 h9
  obtain ⟨p11,h11⟩ := run338 h10
  obtain ⟨p12,h12⟩ := run340 h11
  obtain ⟨p13,h13⟩ := run342 h12
  have path := p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (p6.cons (p7.cons (p8.cons (p9.cons (p10.cons (p11.cons (p12.cons (p13))))))))))))
  refine ⟨_,h13,?_,?_,path⟩
  · intro r hr ne
    have ok := c.loaded.registers r hr
    simp [saved] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try contradiction
    all_goals
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ok
      simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,savedValue,reg,hx]
  · simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert]
end Quic.HistoryReserve.RVBody
