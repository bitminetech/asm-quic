import Proofs.QuicAckFrameRISCV64Exit

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.StreamDropRx (readLE_agree)
open Quic.HeapAlloc.Registered (offset_nat)

theorem Saved.answer (e : Loaded l a) {m : Bytes} (h : Saved a m) (w : Address) :
    Saved a (written m a.b.answer w) := by
  intro i hi
  refine Eq.trans ?_ (h i hi)
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro k hk
  have cell := save_cell e i hi
  let v := saveBase a.b + BitVec.ofNat 64 (8 * i)
  have pos : (v + BitVec.ofNat 64 k).toNat = v.toNat+k :=
    offset_nat (r := ⟨v,8⟩) cell.fit (w := 1) hk (by decide)
  apply if_neg
  intro hit
  refine e.geometry.outputApart (r := a.b.stack .linuxRV) (by simp) _ ?_ (offset_in e.geometry.stack cell.read hk)
  change a.b.output.Contains (v + BitVec.ofNat 64 k)
  simp only [Region.Contains,Buffers.output,pos]
  exact hit

def answerLog (b : Buffers) : List Event :=
  [⟨b.entry + 616,fetchWidth (address b.entry 616) 616,[(.write,b.answer,8)]⟩,
   ⟨b.entry + 620,fetchWidth (address b.entry 620) 620,[]⟩]

theorem answerScope (e : Loaded l a) : Scoped .linuxRV a.b (answerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold answerLog
  refine Scoped.cons (g.observed (d := 616) (w := (fetchWidth (address a.b.entry 616) 616)) (by rw [len];have := (fw 616).2; omega) (fw 616).1 (singleAccess (show Allowed .linuxRV a.b (.write,a.b.answer,8) from .inl (by simp [inside,Buffers.output])))) ?_
  refine Scoped.cons (g.observed (d := 620) (w := (fetchWidth (address a.b.entry 620) 620)) (by rw [len];have := (fw 620).2; omega) (fw 620).1 noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded l a) : Scoped .linuxRV a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl
  unfold exitLog
  refine Scoped.cons (g.observed (d := 622) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 0,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 624) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 8,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 626) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 16,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 628) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 24,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 630) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 32,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 632) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 40,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 634) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 48,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 636) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 56,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 638) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 64,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 640) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 72,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 642) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 644) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
