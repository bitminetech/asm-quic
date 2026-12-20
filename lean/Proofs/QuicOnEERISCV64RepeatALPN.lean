import Proofs.QuicOnEERISCV64NegotiationSites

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

def repeatALPNLog (b : Buffers) : List Event :=
  [⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[]⟩]

theorem repeatALPNScope (e : Loaded l a) : Scoped .linuxRV a.b (repeatALPNLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 286)
    (by change 286 + _ ≤ 388;have := (fw 286).2;omega) (fw 286).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 388;have := (fw 290).2;omega) (fw 290).1 noAccess) ?_
  exact .empty

theorem repeatALPN (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 286 cur xs q mark) :
    ∃ t, Route engine .linuxRV a.b c ((repeatALPNLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if q.negotiated then 340 else 292) cur xs q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst286 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 1 rfl
  let u := regStep l.actualEntry 286 s 10 (indicators q &&& 1)
  change At (a := a) l u 290 at p1
  have g1 : ScanAt l a u 290 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (indicators q &&& 1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 340)
    (by decide +kernel) (inst290 u (e.controls _ p1.frame).2.1) .ne 50 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 286) 286 s,observe (address l.actualEntry 290) 290 u] =
      repeatALPNLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (repeatALPNScope e)
  have flag : (indicators q &&& 1) ≠ 0 ↔ q.negotiated = true := by
    unfold indicators
    cases q.negotiated <;> cases q.params.isSome <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  have cursor : HasWord u 19 cur := h.cursor.regKeep (by decide)
  cases eq : q.negotiated
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨⟨⟨br.2,g1.exit.sp.skip,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.skip,g1.limit.skip,g1.work.skip,g1.flags.skip,?_⟩,h.input,cursor.skip⟩⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.skip,hi.skip⟩
  · simp only [eq,Bool.false_eq_true,if_true,if_false] at br run ⊢
    refine ⟨_,run,⟨⟨⟨br.2,g1.exit.sp.jump,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.jump,g1.limit.jump,g1.work.jump,g1.flags.jump,?_⟩,h.input,cursor.jump⟩⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.jump,hi.jump⟩

end Quic.OnEE.RISCV64
