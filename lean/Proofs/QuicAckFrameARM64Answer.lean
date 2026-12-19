import Proofs.QuicAckFrameARM64Exit

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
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
  refine e.geometry.outputApart (r := a.b.stack os.profile) (by simp) _ ?_ (offset_in e.geometry.stack cell.read hk)
  change a.b.output.Contains (v + BitVec.ofNat 64 k)
  simp only [Region.Contains,Buffers.output,pos]
  exact hit

def answerLog (b : Buffers) : List Event :=
  [⟨b.entry + 640,4,[(.write,b.answer,8)]⟩,
   ⟨b.entry + 644,4,[]⟩,
   ⟨b.entry + 648,4,[]⟩]

theorem answerScope (e : Loaded l a) : Scoped os.profile a.b (answerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold answerLog
  refine Scoped.cons (g.observed (d := 640) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.answer,8) from .inl (by simp [inside,Buffers.output])))) ?_
  refine Scoped.cons (g.observed (d := 644) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 648) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded l a) : Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold exitLog
  refine Scoped.cons (g.observed (d := 652) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b + 48,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 656) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b + 32,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 660) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b + 16,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 664) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b + 0,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 668) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
