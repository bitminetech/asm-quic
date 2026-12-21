import Proofs.QuicPacketBuildRISCV64TokenSetup

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

def tokenBackLog (b : Buffers) : List Event :=
  [⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[]⟩]

theorem tokenBackScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenBackLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 334)
    (by change 334 + _ ≤ 520;have := (fw 334).2;omega) (fw 334).1 noAccess) ?_
  exact .empty

def tokenCopyLog (b : Buffers) :=
  tokenTestLog b ++ if retryCount b = 0 then [] else
    tokenSetupLog b ++ copyLog .token b (tokenMove b) ++ tokenBackLog b

theorem tokenCopyScope (e : Loaded l a) (ok : retryCount a.b ≤ retryBudget a.b) :
    Scoped .linuxRV a.b (tokenCopyLog a.b) := by
  refine (tokenTestScope e).append ?_
  split
  · exact .empty
  · exact ((tokenSetupScope e).append (copyScope (j := .token) e (e.geometry.tokenRoom ok))).append
      (tokenBackScope e)

theorem tokenCopyCost (b : Buffers) (ok : retryCount b ≤ retryBudget b) :
    (tokenCopyLog b).length ≤ 8140 := by
  have h := copyCost .token b (tokenMove b)
  have eq : (tokenMove b).count = retryCount b := rfl
  have : (tokenTestLog b).length = 2 := rfl
  have : (tokenSetupLog b).length = 3 := rfl
  have : (tokenBackLog b).length = 1 := rfl
  unfold retryBudget at ok
  unfold tokenCopyLog
  split <;> simp only [List.length_append,List.length_nil] <;> omega

theorem tokenCopy (e : Loaded l a) (c : Sized l a s) (ok : retryCount a.b ≤ retryBudget a.b) :
    ∃ t, Path engine .linuxRV a.b (tokenCopyLog a.b) s t ∧
      LengthReady l a t (initialBytes a.b (bytes a a.initial)) := by
  obtain ⟨u,test,branch⟩ := tokenTest e c
  unfold tokenCopyLog
  by_cases z : retryCount a.b = 0
  · rw [if_pos z,List.append_nil]
    rw [if_pos z] at branch
    exact ⟨_,test,branch⟩
  rw [if_neg z] at branch
  rw [if_neg z]
  have g := e.geometry
  obtain ⟨w,setup,ready⟩ := tokenSetup e branch
  obtain ⟨v,copy,h,sprec,put,dst⟩ := copyRun e ready (g.tokenRoom ok) (sizedBytes_size _ _).symm
  rw [initialEnd a.b (bytes a a.initial)] at dst
  let dest := a.b.atByte (initialBytes a.b (bytes a a.initial)).length
  obtain ⟨r,p⟩ := one_add e h.atSite (lhs := 0) (rhs := 10) (dst := 22) (by decide +kernel)
    (inst334 v (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl dst rfl
  rw [show (0 : Address)+dest = dest by simp] at r p
  let t := regStep l.actualEntry 334 v 22 dest
  have back : Path engine .linuxRV a.b (tokenBackLog a.b) v t := by
    rw [tokenBackLog,e.located.entry]
    exact r.path
  exact ⟨t,test.append ((setup.append copy).append back),h.regNext p (by decide),
    sprec.regKeep (by decide),put,word_set (validReg _ (by decide)) _⟩

end Quic.PacketBuild.RISCV64
