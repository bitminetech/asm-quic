import Proofs.QuicOnEERemember
import Proofs.QuicOnEERISCV64Duplicate

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def markLog (b : Buffers) : List Event :=
  [⟨address b.entry 310,fetchWidth (address b.entry 310) 310,[]⟩,
   ⟨address b.entry 312,fetchWidth (address b.entry 312) 312,[]⟩,
   ⟨address b.entry 314,fetchWidth (address b.entry 314) 314,[]⟩,
   ⟨address b.entry 316,fetchWidth (address b.entry 316) 316,[]⟩]

theorem markScope (e : Loaded l a) : Scoped .linuxRV a.b (markLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 310)
    (by change 310 + _ ≤ 388;have := (fw 310).2;omega) (fw 310).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by change 312 + _ ≤ 388;have := (fw 312).2;omega) (fw 312).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 314)
    (by change 314 + _ ≤ 388;have := (fw 314).2;omega) (fw 314).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by change 316 + _ ≤ 388;have := (fw 316).2;omega) (fw 316).1 noAccess) ?_
  exact .empty

theorem saveParameters (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkAt l a s 310 cur payload xs q mark) (fresh : q.params = none) :
    ∃ t, Route engine .linuxRV a.b c ((markLog a.b).map Observation.step) s t ∧
      LoopAt l a t 96 (endOf cur payload) xs (remember q payload) cur := by
  have g := h.loop.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 10) (dst := 24) (by decide +kernel)
    (inst310 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl h.start rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 310 s 24 cur
  change At (a := a) l u 312 at p1
  have last : HasWord u 23 (endOf cur payload) := h.last.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 23) (dst := 18) (by decide +kernel)
    (inst312 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl last rfl
  rw [show (0 : Address) + endOf cur payload = endOf cur payload by simp] at r1 p2
  let v := regStep l.actualEntry 312 u 18 (endOf cur payload)
  change At (a := a) l v 314 at p2
  have prior : HasWord v 21 (indicators q) := (g.flags.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 21) (dst := 21)
    (by decide +kernel) (inst314 v (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ prior 2 rfl
  let w := regStep l.actualEntry 314 v 21 (indicators q + 2)
  change At (a := a) l w 316 at p3
  obtain ⟨r3,p4⟩ := one_jal e p3 (dest := 96) (by decide +kernel)
    (inst316 w (e.controls _ p3.frame).2.1) (-220) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 310) 310 s,observe (address l.actualEntry 312) 312 u,
      observe (address l.actualEntry 314) 314 v,observe (address l.actualEntry 316) 316 w] =
      markLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append (r2.path.append r3.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [events] at path
  have keep {j : Nat} {val : Address} (a24 : xreg j ≠ xreg 24) (a18 : xreg j ≠ xreg 18)
      (a21 : xreg j ≠ xreg 21) (before : HasWord s j val) : HasWord w j val :=
    ((before.regKeep a24).regKeep a18).regKeep a21
  have lo : HasWord u 24 cur := word_set (validReg _ (by decide)) _
  have hi : HasWord v 18 (endOf cur payload) := word_set (validReg _ (by decide)) _
  have low : HasWord w 24 cur := (lo.regKeep (by decide)).regKeep (by decide)
  have high : HasWord w 18 (endOf cur payload) := hi.regKeep (by decide)
  have flags : HasWord w 21 (indicators (remember q payload)) := by
    rw [rememberAdd fresh]
    exact word_set (validReg _ (by decide)) _
  have w2 : HasWord w 2 (a.b.fp .linuxRV) :=
    keep (j := 2) (by decide) (by decide) (by decide) f.sp
  have w9 : HasWord w 9 a.b.connection :=
    keep (j := 9) (by decide) (by decide) (by decide) g.conn
  have w20 : HasWord w 20 a.b.stop :=
    keep (j := 20) (by decide) (by decide) (by decide) g.limit
  have w26 : HasWord w 26 a.b.work :=
    keep (j := 26) (by decide) (by decide) (by decide) g.work
  have w19 : HasWord w 19 (endOf cur payload) :=
    keep (j := 19) (by decide) (by decide) (by decide) h.loop.cursor
  refine ⟨_,.block path (markScope e),⟨⟨p4,w2.jump,f.bank⟩,g.outside,?_,
    w9.jump,w20.jump,w26.jump,flags.jump,?_⟩,h.loop.input,w19.jump⟩
  · exact rememberDeferred h.input
  · intro data eq
    change some payload = some data at eq
    cases eq
    exact ⟨low.jump,high.jump⟩

end Quic.OnEE.RISCV64
