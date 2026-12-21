import Proofs.QuicFramesOutRISCV64BranchSites
import Proofs.QuicFramesOutRISCV64AppSites
import Proofs.QuicFramesOutRISCV64AppSites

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

def appMoveLog (b : Buffers) : List Event :=
  [⟨address b.entry 850,fetchWidth (address b.entry 850) 850,[(.read,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 852,fetchWidth (address b.entry 852) 852,[]⟩]

theorem appMoveScope (e : Loaded l a) : Scoped .linuxRV a.b (appMoveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 850)
    (by change 850 + _ ≤ 1012;have := (fw 850).2;omega) (fw 850).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 144,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 144) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 852)
    (by change 852 + _ ≤ 1012;have := (fw 852).2;omega) (fw 852).1 noAccess) ?_
  exact .empty


theorem appMove (e : Loaded l a) (h : Active l a s 850 n) {d : Nat}
    (answer : (wordAt (bytes a s) (scratchAt .linuxRV a.b 32)).toNat = d) :
    ∃ t, Path engine .linuxRV a.b (appMoveLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t 854 (n+d) := by
  let v := BitVec.ofNat 64 d
  have val : wordAt (bytes a s) (scratchAt .linuxRV a.b 32) = v := by
    simp [v,← answer]
  have cursor : a.b.atByte n + v = a.b.atByte (n+d) := atByte_add a.b n d
  have g := e.geometry
  have addr : scratchAt .linuxRV a.b 32 = cell .linuxRV a.b 144 := by rfl
  have ok : canRead a.b (cell .linuxRV a.b 144) 8 :=
    ⟨by decide,g.cellAlign (d := 144) (by decide) (by decide),
      .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
        (g.frameWord (off := 144) (by decide) (by decide)))))⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 144) 8 = v :=
    (mappedWord (a := a) (s := s) (subvalid g.scratch g.appOut) rfl).trans val
  obtain ⟨r,p⟩ := one_load8 e h.atSite (src := 2) (dst := 5) (by decide +kernel)
    (inst850 s (e.controls _ h.atSite.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 144 rfl (cell .linuxRV a.b 144) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r p
  let u := regStep l.actualEntry 850 s 5 v
  change At (a := a) l u 852 at p
  have start := h.regNext p (by decide)
  have path := r.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 850,fetchWidth (address l.actualEntry 850) 850,
    [(.read,reg s .x2+144,8)]⟩] s u at path
  rw [reg2 h.sp] at path
  have step : HasWord u 5 v := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p (lhs := 19) (rhs := 5) (dst := 19) (by decide +kernel)
    (inst852 u (e.controls _ p.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ start.cursor step rfl
  rw [cursor] at r1 p2
  rw [appMoveLog,e.located.entry]
  exact ⟨_,path.append r1.path,rfl,p2,
    (h.sp.regKeep (by decide)).regKeep (by decide),
    (h.arena.regKeep (by decide)).regKeep (by decide),
    (h.packet.regKeep (by decide)).regKeep (by decide),
    (h.connection.regKeep (by decide)).regKeep (by decide),
    word_set (validReg _ (by decide)) _,
    (h.limit.regKeep (by decide)).regKeep (by decide),
    (h.report.regKeep (by decide)).regKeep (by decide),
    (h.sprec.regKeep (by decide)).regKeep (by decide),
    (h.space.regKeep (by decide)).regKeep (by decide),
    (h.start.regKeep (by decide)).regKeep (by decide)⟩

end Quic.FramesOut.RISCV64
