import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Save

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

def pushedEvents (k : Public) :=
  [cpu k 0 1 none (some ((Offset (frame k.b).base 120),8)),
       cpu k 1 1 none (some ((Offset (frame k.b).base 112),8)),
       cpu k 2 2 none (some ((Offset (frame k.b).base 104),8)),
       cpu k 4 2 none (some ((Offset (frame k.b).base 96),8)),
       cpu k 6 2 none (some ((Offset (frame k.b).base 88),8)),
       cpu k 8 2 none (some ((Offset (frame k.b).base 80),8))]

theorem savedAmbient (c : Call os) (s : Cpu) (j n : Nat) :
    HeapFree.X86_64.ambient (save c s j n) = HeapFree.X86_64.ambient s := rfl

theorem pushes (c : Call os) :
    ∃ s, Saving c 6 10 s ∧ HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s ∧
      s.regs.rdi = c.d.b.state ∧ s.regs.rsi = c.d.b.request ∧ Route c c.s (pushedEvents c.d.key) s := by
  have h0 : Saving c 0 0 c.s := by
    refine ⟨MemoryView.init c.data.state,c.live,?_,?_⟩
    · rw [c.sp];simp only [Offset,frame];bv_omega
    · rw [c.pc];simp [Offset]
  obtain ⟨p1,h1⟩ := saveOne 0 0 1 .rbx h0 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p2,h2⟩ := saveOne 1 1 1 .rbp h1 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p3,h3⟩ := saveOne 2 2 2 .r12 h2 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p4,h4⟩ := saveOne 3 4 2 .r13 h3 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p5,h5⟩ := saveOne 4 6 2 .r14 h4 (by decide) (by decide) rfl rfl rfl
  obtain ⟨p6,h6⟩ := saveOne 5 8 2 .r15 h5 (by decide) (by decide) rfl rfl rfl
  refine ⟨_,h6,?_,?_,?_,p1.cons (p2.cons (p3.cons (p4.cons (p5.cons p6))))⟩
  · simp only [savedAmbient]
  · simp only [save,c.state]
  · simp only [save,c.input]

end Quic.HistoryReserve.X86_64
