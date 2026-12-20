import Proofs.QuicAppFramesEcho
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64EchoByte

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.Put24.Contract (Profile)
variable {start i n : Nat}


def echoPC (n : Nat) : Nat := if n = 0 then 234 else 218

theorem echoIter (e : Loaded l a) (m : EchoAt l a s 218 start i (n+1)) :
    ∃ t, Path engine .linuxRV a.b (echoStep a.b (start+1) i) s t ∧
      EchoAt l a t (echoPC n) start (i+1) n ∧
      ByteWrite (bytes a s) (bytes a t) (fieldDest a.b (start+1) i) (bytes a s (echoSource a.b i).toNat) := by
  obtain ⟨u,first,h,put⟩ := copyEchoByte e m
  have endAt := h.remaining
  have branch := one_branch e h.active.atSite (lhs := 12) (rhs := 0) (target := 218)
    (by decide +kernel) (inst232 u (e.controls _ h.active.atSite.frame).2.1) .ne (-14)
    _ 0 (.inr (validReg _ (by decide))) (.inl rfl) h.count rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have iffZero : BitVec.ofNat 64 n = 0 ↔ n = 0 := by
    constructor
    · intro zero
      have := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · rintro rfl;rfl
  have test : Quic.HeapFree.RISCV64.Condition.ne.holds (BitVec.ofNat 64 n) 0 =
      decide (n ≠ 0) := decide_eq_decide.mpr (not_congr iffZero)
  have log :
      (echoStep a.b (start+1) i).take 5 ++ [observe (address l.actualEntry 232) 232 u] =
      echoStep a.b (start+1) i := by rw [← e.located.entry];rfl
  simp only [test,decide_eq_true_eq] at branch
  by_cases zero : n = 0
  · rw [if_neg (fun ne => ne zero),if_neg (fun ne => ne zero)] at branch
    have path := first.append branch.1.path
    rw [log] at path
    refine ⟨_,path,⟨?_,endAt,h.fit,skip_keeps h.source (by decide) (by decide),
      skip_keeps h.dest (by decide) (by decide),skip_keeps h.count (by decide) (by decide)⟩,put⟩
    rw [echoPC,if_pos zero]
    exact h.active.skipNext branch.2
  · rw [if_pos zero,if_pos zero] at branch
    have path := first.append branch.1.path
    rw [log] at path
    refine ⟨_,path,⟨?_,endAt,h.fit,jump_keeps h.source (by decide) (by decide),
      jump_keeps h.dest (by decide) (by decide),jump_keeps h.count (by decide) (by decide)⟩,put⟩
    rw [echoPC,if_neg zero]
    exact h.active.jumpNext branch.2

def echoLoopLog (b : Buffers) (start i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => echoStep b (start+1) i ++ echoLoopLog b start (i+1) n

theorem echoStepScope (e : Loaded l a) (room : start+9 ≤ a.b.q.room) (hi : i < 8) :
    Scoped .linuxRV a.b (echoStep a.b (start+1) i) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth;split <;> decide
  have bound (d : Nat) (h : d ≤ 232) : d + fetchWidth (address a.b.entry d) d ≤ (a.b.code .linuxRV).size := by
    change _ ≤ 774;have := (fw d).2;omega
  refine Scoped.cons (g.observed (d := 218) (bound _ (by decide)) (fw _).1
    (singleAccess (x := (.read,echoSource a.b i,1))
      (show reads .linuxRV a.b (echoSource a.b i) 1 from .inl (echoRange g hi)))) ?_
  refine Scoped.cons (g.observed (d := 222) (bound _ (by decide)) (fw _).1
    (singleAccess (x := (.write,fieldDest a.b (start+1) i,1))
      (g.atByteWrite (n := start + 1 + i) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 226) (bound _ (by decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 228) (bound _ (by decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 230) (bound _ (by decide)) (fw _).1 noAccess) ?_
  exact Scoped.cons (g.observed (d := 232) (bound _ (by decide)) (fw _).1 noAccess) .empty

end Quic.AppFrames.RISCV64
