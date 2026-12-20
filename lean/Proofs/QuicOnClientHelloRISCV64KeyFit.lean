import Proofs.QuicOnClientHelloRISCV64KeyFitSites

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

def keyFitLog (p : Quic.Put24.Contract.Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 1090,fetchWidth (address b.entry 1090) 1090,[]⟩,
   ⟨address b.entry 1094,fetchWidth (address b.entry 1094) 1094,[]⟩]

theorem keyFitScope (e : Loaded l a) : Scoped .linuxRV a.b (keyFitLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1090)
    (by change 1090 + _ ≤ 1482;have := (fw 1090).2;omega) (fw 1090).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1094)
    (by change 1094 + _ ≤ 1482;have := (fw 1094).2;omega) (fw 1094).1 noAccess) ?_
  exact .empty

theorem keyFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children RAMMachine) {tag : Nat}
    (entry : ElementAt l a s (afterField .shareLength) cur last xs ys q mark n)
    (key : TagAt a s tag) :
    ∃ t, Route engine .linuxRV a.b c ((keyFitLog .linuxRV a.b).map Observation.step) s t ∧
      (if xs.length < n then ScanAt l a t 1412 q mark
       else ElementAt l a t 1098 cur last xs ys q mark n ∧
        TagAt a t tag ∧ HasWord t 6 (cur + BitVec.ofNat 64 n)) := by
  have h := entry.val
  have g := h.scan
  have f := g.exit
  have eq : last.toNat < (cur + BitVec.ofNat 64 n).toNat ↔ xs.length < n := by
    rw [h.input.span.candidate room h.bound,← h.input.extent]
    omega
  obtain ⟨r0,p1⟩ := one_add e f.pc (lhs := 10) (rhs := 11) (dst := 6) (by decide +kernel)
    (inst1090 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.next h.value rfl
  let u := regStep l.actualEntry 1090 s 6 (cur + BitVec.ofNat 64 n)
  change At (a := a) l u 1094 at p1
  have ready : ScanAt l a u 1094 q mark := g.afterReg p1 (by decide)
  have guess : HasWord u 6 (cur + BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have limit : HasWord u 19 last := h.limit.regKeep (by decide)
  have next : HasWord u 10 cur := h.next.regKeep (by decide)
  have saved : HasWord u 23 last := entry.endPtr.regKeep (by decide)
  have value : HasWord u 11 (BitVec.ofNat 64 n) := h.value.regKeep (by decide)
  have cmp := one_bltu e p1 (lhs := 23) (rhs := 6) (target := 1412)
    (by decide +kernel) (inst1094 u (e.controls _ p1.frame).2.2) 318 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) saved guess rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1090) 1090 s,observe (address l.actualEntry 1094) 1094 u] =
      keyFitLog .linuxRV a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [observe (address l.actualEntry 1090) 1090 s,
    observe (address l.actualEntry 1094) 1094 u] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (keyFitScope e)
  simp only [eq] at cmp run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at cmp run ⊢
    exact ⟨_,run,ready.jump cmp.2⟩
  · simp only [decide_eq_true_eq,if_neg large] at cmp run ⊢
    exact ⟨_,run,⟨⟨ready.skip cmp.2,h.input,next.skip,value.skip,h.bound,limit.skip⟩,saved.skip⟩,
      key,guess.skip⟩

end Quic.OnClientHello.RISCV64.Inner
