import Proofs.QuicTPReadRISCV64TokenCopySites
import Proofs.QuicTPReadTokenMask

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tokenSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 630,fetchWidth (address b.entry 630) 630,[]⟩,
   ⟨address b.entry 632,fetchWidth (address b.entry 632) 632,[]⟩,
   ⟨address b.entry 634,fetchWidth (address b.entry 634) 634,[]⟩]

theorem tokenSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 630)
    (by change 630 + _ ≤ 1088;have := (fw 630).2;omega) (fw 630).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 632)
    (by change 632 + _ ≤ 1088;have := (fw 632).2;omega) (fw 632).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 634)
    (by change 634 + _ ≤ 1088;have := (fw 634).2;omega) (fw 634).1 noAccess) ?_
  exact .empty

theorem tokenSetup (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 630 cur wire q 2) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((tokenSetupLog a.b).map Observation.step) s t ∧
      MarkedAt l a t 636 cur wire q 2 ∧ HasWord t 10 (tokenBase .linuxRV a.b) ∧
      HasWord t 11 cur ∧ HasWord t 12 16 ∧ HasWord t 24 last := by
  obtain ⟨r0,p1⟩ := one_addi e h.pc (src := 2) (dst := 10) (by decide +kernel)
    (tokenMoveDecode0 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.sp 248 rfl
  let u := regStep l.actualEntry 630 s 10 (tokenBase .linuxRV a.b)
  change At (a := a) l u 632 at p1
  have dst : HasWord u 10 (tokenBase .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have src : HasWord u 19 cur := h.cursor.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 19) (dst := 11) (by decide +kernel)
    (tokenMoveDecode1 u (e.controls _ p1.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 cur (by simp [HasWord]) src rfl
  rw [show (0 : Address)+cur = cur by simp] at r1 p2
  let w := regStep l.actualEntry 632 u 11 cur
  change At (a := a) l w 634 at p2
  have data : HasWord w 11 cur := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_reg e p2 (n := 12) (by decide +kernel)
    (tokenMoveDecode2 w (e.controls _ p2.frame).2.1) (validReg _ (by decide)) 16
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let t := regStep l.actualEntry 634 w 12 16
  change At (a := a) l t 636 at p3
  have log : [observe (address l.actualEntry 630) 630 s,observe (address l.actualEntry 632) 632 u,
      observe (address l.actualEntry 634) 634 w] = tokenSetupLog a.b := by
    rw [← e.located.entry];rfl
  have path := (r0.path.append r1.path).append r2.path
  change Path engine .linuxRV a.b [_,_,_] s t at path
  rw [log] at path
  refine ⟨t,.block path (tokenSetupScope e),⟨p3,?_,?_,?_,?_,?_,h.mem⟩,
    (dst.regKeep (by decide)).regKeep (by decide),data.regKeep (by decide),
    word_set (validReg _ (by decide)) _,?_⟩
  all_goals repeat apply HasWord.regKeep <;> try decide
  all_goals first | exact h.sp | exact h.conn | exact h.cursor | exact h.stop | exact h.seen | exact finish

end Quic.TPRead.RISCV64
