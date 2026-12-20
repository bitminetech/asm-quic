import Proofs.QuicOnEERISCV64RepeatALPN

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
variable {q : Pending} {mark cur : Address} {xs : Wire}

def approveLog (b : Buffers) : List Event :=
  [⟨address b.entry 292,fetchWidth (address b.entry 292) 292,[]⟩,
   ⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[]⟩]

theorem approveScope (e : Loaded l a) : Scoped .linuxRV a.b (approveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 292)
    (by change 292 + _ ≤ 388;have := (fw 292).2;omega) (fw 292).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 388;have := (fw 294).2;omega) (fw 294).1 noAccess) ?_
  exact .empty

theorem approve (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 292 cur xs q mark) (fresh : q.negotiated = false) :
    ∃ t, Route engine .linuxRV a.b c ((approveLog a.b).map Observation.step) s t ∧
      LoopAt l a t 96 cur xs {q with negotiated := true} mark := by
  have g := h.scan
  have f := g.exit
  have flag : indicators {q with negotiated := true} = indicators q + 1 := by
    simp only [indicators,fresh]
    cases q.params.isSome <;> decide
  obtain ⟨r0,p1⟩ := one_addi e f.pc (src := 21) (dst := 21)
    (by decide +kernel) (inst292 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ g.flags 1 rfl
  let w := regStep l.actualEntry 292 s 21 (indicators q + 1)
  change At (a := a) l w 294 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 96) (by decide +kernel)
    (inst294 w (e.controls _ p1.frame).2.1) (-198) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path : Path engine .linuxRV a.b (approveLog a.b) s (jumpStep l.actualEntry 294 w (address l.actualEntry 96)) := by
    unfold approveLog;rw [e.located.entry]
    exact r0.path.append r1.path
  have flags : HasWord w 21 (indicators {q with negotiated := true}) := by
    rw [flag];exact word_set (validReg _ (by decide)) _
  have changed : ScanAt l a w 294 {q with negotiated := true} mark := by
    refine ⟨⟨p1,f.sp.regKeep (by decide),f.bank⟩,g.outside,g.deferred,g.conn.regKeep (by decide),
      g.limit.regKeep (by decide),g.work.regKeep (by decide),flags,?_⟩
    intro data eq
    obtain ⟨lo,hi⟩ := g.params _ eq
    exact ⟨lo.regKeep (by decide),hi.regKeep (by decide)⟩
  have cursor : HasWord w 19 cur := h.cursor.regKeep (by decide)
  refine ⟨_,.block path (approveScope e),⟨⟨p2,changed.exit.sp.jump,changed.exit.bank⟩,changed.outside,
    changed.deferred,changed.conn.jump,changed.limit.jump,changed.work.jump,flags.jump,?_⟩,
    h.input,cursor.jump⟩
  intro data eq
  obtain ⟨lo,hi⟩ := changed.params _ eq
  exact ⟨lo.jump,hi.jump⟩

end Quic.OnEE.RISCV64
