import Proofs.QuicFramesOutRISCV64AckResetSites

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

open Quic.StreamFree.Registered (wordAt)

def ackTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[(.read,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 172,fetchWidth (address b.entry 172) 172,[]⟩]

theorem ackTestScope (e : Loaded l a) : Scoped .linuxRV a.b (ackTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 1012;have := (fw 170).2;omega) (fw 170).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 136,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 136) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 172)
    (by change 172 + _ ≤ 1012;have := (fw 172).2;omega) (fw 172).1 noAccess) ?_
  exact .empty


theorem ackTest (e : Loaded l a) (h : Active l a s 170 n) {v : Address}
    (answer : wordAt (bytes a s) (scratchAt .linuxRV a.b 24) = v) :
    ∃ t, Path engine .linuxRV a.b (ackTestLog a.b) s t ∧ t.mem = s.mem ∧ HasWord t 5 v ∧
      Active l a t (if v = 0 then 474 else 176) n := by
  have g := e.geometry
  have addr : scratchAt .linuxRV a.b 24 = cell .linuxRV a.b 136 := by rfl
  have ok : canRead a.b (cell .linuxRV a.b 136) 8 :=
    ⟨by decide,g.cellAlign (d := 136) (by decide) (by decide),
      .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
        (g.frameWord (off := 136) (by decide) (by decide)))))⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 136) 8 = v :=
    (mappedWord (a := a) (s := s) (subvalid g.scratch g.ackOut) rfl).trans answer
  obtain ⟨r,p⟩ := one_load8 e h.atSite (src := 2) (dst := 5) (by decide +kernel)
    (inst170 s (e.controls _ h.atSite.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 136 rfl (cell .linuxRV a.b 136) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r p
  let u := regStep l.actualEntry 170 s 5 v
  change At (a := a) l u 172 at p
  have start := h.regNext p (by decide)
  have path := r.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 170,fetchWidth (address l.actualEntry 170) 170,
    [(.read,reg s .x2+136,8)]⟩] s u at path
  rw [reg2 h.sp] at path
  have run := one_branch e p (lhs := 5) (rhs := 0) (target := 474) (by decide +kernel)
    (inst172 u (e.controls _ p.frame).2.2) .eq 302 v 0
    (.inr (validReg _ (by decide))) (.inl rfl) (word_set (validReg _ (by decide)) _) rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds] at run
  rw [ackTestLog,e.located.entry]
  by_cases z : v = 0
  · simp only [decide_eq_true_eq,if_pos z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,HasWord.jump (word_set (validReg _ (by decide)) _),start.jumpNext run.2⟩
  · simp only [decide_eq_true_eq,if_neg z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,HasWord.skip (word_set (validReg _ (by decide)) _),start.skipNext run.2⟩

end Quic.FramesOut.RISCV64
