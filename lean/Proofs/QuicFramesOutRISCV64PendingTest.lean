import Proofs.QuicFramesOutRISCV64PendingBack

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)

def queryTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 136,fetchWidth (address b.entry 136) 136,[(.read,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 138,fetchWidth (address b.entry 138) 138,[]⟩]

theorem queryTestScope (e : Loaded l a) : Scoped .linuxRV a.b (queryTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 136)
    (by change 136 + _ ≤ 1012;have := (fw 136).2;omega) (fw 136).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 128,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 128) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 138)
    (by change 138 + _ ≤ 1012;have := (fw 138).2;omega) (fw 138).1 noAccess) ?_
  exact .empty


theorem queryTest (e : Loaded l a) (h : Active l a s 136 n) {v : Address}
    (answer : read64 (mappedRead a.physical s) (scratchAt .linuxRV a.b 16) = v) :
    ∃ t, Path engine .linuxRV a.b (queryTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if v = 0 then 474 else 142) n := by
  have g := e.geometry
  have addr : scratchAt .linuxRV a.b 16 = cell .linuxRV a.b 128 := by rfl
  have ok : canRead a.b (cell .linuxRV a.b 128) 8 :=
    ⟨by decide,g.cellAlign (d := 128) (by decide) (by decide),
      .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
        (g.frameWord (off := 128) (by decide) (by decide)))))⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 128) 8 = v :=
    (Quic.AppPending.RISCV64.read64_bytes _ _).trans answer
  obtain ⟨r,p⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst136 s (e.controls _ h.atSite.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 128 rfl (cell .linuxRV a.b 128) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r p
  let u := regStep l.actualEntry 136 s 10 v
  change At (a := a) l u 138 at p
  have start := h.regNext p (by decide)
  have path := r.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 136,fetchWidth (address l.actualEntry 136) 136,
    [(.read,reg s .x2+128,8)]⟩] s u at path
  rw [reg2 h.sp] at path
  have run := one_branch e p (lhs := 10) (rhs := 0) (target := 474) (by decide +kernel)
    (inst138 u (e.controls _ p.frame).2.2) .eq 336 v 0
    (.inr (validReg _ (by decide))) (.inl rfl) (word_set (validReg _ (by decide)) _) rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds] at run
  rw [queryTestLog,e.located.entry]
  by_cases z : v = 0
  · simp only [decide_eq_true_eq,if_pos z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,start.jumpNext run.2⟩
  · simp only [decide_eq_true_eq,if_neg z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,start.skipNext run.2⟩

end Quic.FramesOut.RISCV64
