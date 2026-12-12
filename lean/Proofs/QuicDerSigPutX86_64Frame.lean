import Proofs.QuicDerSigPutX86_64Ready

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut.X86_64 (atPC write arithmetic logical store returned reg dword cmp)

theorem Frame.trans {s t u : Cpu} (h : Frame s t) (k : Frame t u) : Frame s u := by
  refine ⟨fun r hr => (k.1 r hr).trans (h.1 r hr), k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, ?_⟩
  have eq := congrArg (fun z : Cpu =>
    { z with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle }) k.2.2.2
  exact eq.trans h.2.2.2

theorem Frame.integer {s t : Cpu} (h : Quic.DerIntPut.X86_64.Frame s t) : Frame s t := by
  refine ⟨?_, h.2⟩
  intro r hr
  apply h.1 r <;> intro eq <;> subst r <;> exact hr (by simp)

private theorem scalarFrame (b : Address) (s : Cpu) (i : Nat) (cap : i < 25) :
    Frame s (scalar b s i) := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, rfl, rfl, rfl⟩ <;>
    intro r h <;> cases r <;>
    first | rfl | exact (h (by simp)).elim

private def sequence (b : Address) (s : Cpu) (is : List Nat) : Cpu :=
  is.foldl (scalar b) s

private theorem sequenceFrame (b : Address) (s : Cpu) (is : List Nat)
    (cap : ∀ i ∈ is, i < 25) : Frame s (sequence b s is) := by
  induction is generalizing s with
  | nil => exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  | cons i rest ih =>
    exact (scalarFrame b s i (cap i (.head _))).trans
      (ih (scalar b s i) (fun j hj => cap j (.tail _ hj)))

theorem prologueStable (b : Address) (s : Cpu) : Frame s (prologueState b s) :=
  sequenceFrame b s [0,1,2,3,4,5,6] (by simp)

theorem middleStable (b : Address) (s : Cpu) : Frame s (middleState b s) :=
  sequenceFrame b s [7,8,9,10,11,12,13] (by simp)

theorem finishStable (b : Address) (s : Cpu) : Frame s (finishState b s) :=
  sequenceFrame b s [14,15,16,17,18,19,20,21,22,23,24] (by simp)

end Quic.DerSigPut.X86_64
