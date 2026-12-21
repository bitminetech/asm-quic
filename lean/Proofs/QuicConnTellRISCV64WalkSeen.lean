import Proofs.QuicConnTellRISCV64Round
import Proofs.QuicConnTellWalkResult

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


variable {z : VisitLinks .linuxRV} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {q : Request} {c : Cursor} {top : StreamFree.Shape}
    {other : Invocation} {es fs : WalkLog}

/-- Indexed by masked stream fields, with the heap shape advanced by the
    public block release sequence after every return. -/
def WalkSeen (a : Invocation) (z : VisitLinks .linuxRV) (tx : Nat → List Nat) (q : Request) :
    Cursor → List Nat → List Stream → StreamFree.Shape → WalkLog → Prop
  | _, _, [], _, log => log = (indexLog a.b).map Observation.step
  | c, prior, x::xs, top, es =>
    let out := outcome q c x
    ∃ look log tail, (∃ u v, LookupSeen a u v look) ∧
      VisitSeen a z prior x.index (xs.map Stream.index) (tx x.index) top (call q x) (prepare c x) log ∧
      WalkSeen a z tx q (advance out) (survived prior x out) xs
        (StreamFree.update a.b.extent top (releasedBlocks (tx x.index) out)) tail ∧
      es = roundLog a z x.index look log ++ tail

theorem roundSame (z : VisitLinks .linuxRV) (i : Nat) (look : StreamAtLog) (log : VisitLog)
    (same : a.b = other.b) : roundLog a z i look log = roundLog other z i look log := by
  simp only [roundLog,prepareLog,stageLog,lookupLog,sendLog,same]
  <;> rfl

theorem WalkSeen.pair (left : WalkSeen a z tx q c prior xs top es)
    (right : WalkSeen other z tx q c prior xs top fs)
    (same : a.b = other.b) (links : a.calls = other.calls) : es = fs := by
  induction xs generalizing c prior es fs top with
  | nil =>
    rw [WalkSeen] at left right
    rw [left,right,same]
  | cons x xs ih =>
    rw [WalkSeen] at left right
    obtain ⟨i,l,t,⟨u,v,look⟩,visit,tail,rfl⟩ := left
    obtain ⟨j,r,w,⟨_,_,look'⟩,visit',tail',rfl⟩ := right
    rw [same] at tail
    rw [look.pair look' same links,visit.pair visit' same links,ih tail tail',roundSame z _ _ _ same]

theorem WalkSeen.more {look : StreamAtLog} {log : VisitLog}
    (checked : ∃ u v, LookupSeen a u v look)
    (seen : VisitSeen a z prior x.index (xs.map Stream.index) (tx x.index) top
      (call q x).mask (prepare c x).mask log)
    (tail : WalkSeen a z tx q.mask (advance (outcome q c x))
      (survived prior x (outcome q c x)) (xs.map Stream.mask)
      (StreamFree.update a.b.extent top (releasedBlocks (tx x.index) (outcome q c x))) es) :
    WalkSeen a z tx q.mask c prior ((x::xs).map Stream.mask) top (roundLog a z x.index look log ++ es) := by
  rw [List.map_cons,WalkSeen]
  refine ⟨look,log,es,checked,?_,?_,rfl⟩
  · rw [maskIndices];exact seen
  · simp only [outcome,resultMask,maskBlocks]
    exact tail

end Quic.ConnTell.RISCV64
