import Proofs.QuicAckFrameRISCV64Test

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}
def roomLog (b : Buffers) : List Event :=
  [⟨b.entry + 48,fetchWidth (address b.entry 48) 48,[]⟩]

def afterTest (x : Input) := if room x < 40 then 614 else 52

theorem roomBranch (e : Loaded l a) (p : At (a := a) l s 48) (q : Tested a x s) :
    ∃ t, Runs a (roomLog a.b) s t ∧ At (a := a) l t (afterTest x) ∧ Tested a x t := by

  have step := one_bltu e p (target := 614) (lhs := 6) (rhs := 7) (by decide) 566 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) q.roomEq q.flag rfl
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have small : (40 : Address).toNat = 40 := rfl
  simp only [roomNat,small,decide_eq_true_eq] at step
  by_cases ok : room x < 40
  · simp only [if_pos ok] at step
    obtain ⟨r,d⟩ := step
    have keep : Steady s (jumpStep l.actualEntry 48 s (address l.actualEntry 614)) := (Steady.refl _).jump
    have mem := jumpMem a s l.actualEntry 48 (address l.actualEntry 614)
    refine ⟨_,?_,?_,⟨?_,?_,keep.sp q.core.sp,q.core.state.jump,q.core.request.jump,q.core.answer.jump⟩,
      ?_,q.slot.jump,q.space.jump,q.start.jump,q.roomEq.jump,q.flag.jump⟩
    · rw [roomLog,e.located.entry]
      exact r
    · rw [afterTest,if_pos ok]
      exact d
    · rw [mem];exact q.core.saved
    · rw [mem];exact q.core.stable
    · rw [mem];exact q.view
  · simp only [if_neg ok] at step
    obtain ⟨r,d⟩ := step
    have keep : Steady s (skipStep l.actualEntry 48 s) := (Steady.refl _).skip
    have mem := skipMem a s l.actualEntry 48
    refine ⟨_,?_,?_,⟨?_,?_,keep.sp q.core.sp,q.core.state.skip,q.core.request.skip,q.core.answer.skip⟩,
      ?_,q.slot.skip,q.space.skip,q.start.skip,q.roomEq.skip,q.flag.skip⟩
    · rw [roomLog,e.located.entry]
      exact r
    · rw [afterTest,if_neg ok]
      exact d
    · rw [mem];exact q.core.saved
    · rw [mem];exact q.core.stable
    · rw [mem];exact q.view

def entryLog (b : Buffers) := pushLog b ++ testLog b ++ roomLog b

theorem beginFrame (e : Loaded l a) (h : Inputs a.b (original a) x) :
    ∃ t, Runs a (entryLog a.b) a.initial t ∧ At (a := a) l t (afterTest x) ∧ Tested a x t := by
  obtain ⟨u,r,q⟩ := push_all e
  obtain ⟨w,d,p,c⟩ := test e h q
  obtain ⟨t,f,y,g⟩ := roomBranch e p c
  exact ⟨t,(r.append d).append f,y,g⟩

end Quic.AckFrame.RISCV64
