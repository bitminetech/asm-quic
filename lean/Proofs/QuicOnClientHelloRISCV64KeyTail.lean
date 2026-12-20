import Proofs.QuicOnClientHelloRISCV64KeySelect

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def keyTailLog (b : Buffers) : List Event :=
  [⟨address b.entry 1152,fetchWidth (address b.entry 1152) 1152,[]⟩,
   ⟨address b.entry 1154,fetchWidth (address b.entry 1154) 1154,[]⟩]

theorem keyTailScope (e : Loaded l a) : Scoped .linuxRV a.b (keyTailLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1152)
    (by change 1152 + _ ≤ 1482;have := (fw 1152).2;omega) (fw 1152).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1154)
    (by change 1154 + _ ≤ 1482;have := (fw 1154).2;omega) (fw 1154).1 noAccess) ?_
  exact .empty

theorem keyTail (e : Loaded l a) (c : Children RAMMachine) {payload : Wire}
    (h : KeyAt l a s 1152 cur last payload xs ys q mark) :
    ∃ t, Route engine .linuxRV a.b c ((keyTailLog a.b).map Observation.step) s t ∧
      EntriesAt l a t (loopPC .shares) (endOf cur payload) last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 0) (rhs := 6) (dst := 10) (by decide +kernel)
    (inst1152 s (e.controls _ f.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.next rfl
  rw [show (0 : Address) + endOf cur payload = endOf cur payload by simp] at r0 p1
  let u := regStep l.actualEntry 1152 s 10 (endOf cur payload)
  change At (a := a) l u 1154 at p1
  have live := g.afterReg p1 (by decide)
  have next : HasWord u 10 (endOf cur payload) := word_set (validReg _ (by decide)) _
  have limit : HasWord u 19 last := h.limit.regKeep (by decide)
  have saved : HasWord u 23 last := h.endPtr.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_jal e p1 (dest := 970) (by decide +kernel)
    (inst1154 u (e.controls _ p1.frame).2.1) (-184) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1152) 1152 s,observe (address l.actualEntry 1154) 1154 u] =
      keyTailLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append r1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (keyTailScope e),live.jump p2,h.input,next.jump,limit.jump,saved.jump⟩

end Quic.OnClientHello.RISCV64.Inner
