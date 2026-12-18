import Proofs.QuicSegmentAddRISCV64Clip


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def chooseLog (b : Buffers) (q : Request) (g : Gap) (edge : Nat) :=
  if g.successor = 0 then probeLog b g.link ++ tailLog b
  else aheadLog b g.link g.successor ++ (if edge ≤ q.stop then clipLog b else clipLog b ++ tailLog b)

theorem chooseGap (e : Loaded load a) {g : Gap} {m : Bytes} {ns : List Nat}
    (c : Cursor a.x m g.start g.link ns)
    (it : Iteration a s 60 m g.start g.link) (o : Opening a.x ns g) :
    ∃ t, Runs a (chooseLog a.b a.x.request g (nextStart a.x ns)) s t ∧
      Scoped .linuxRV a.b (chooseLog a.b a.x.request g (nextStart a.x ns)) ∧
      Chosen a t m g ∧ (chooseLog a.b a.x.request g (nextStart a.x ns)).length ≤ 40 := by
  cases o with
  | @last pos anchor more =>
    obtain ⟨u,r,scope,l⟩ := probe e c it more
    rw [show StreamDropRx.first [] = 0 from rfl,if_pos rfl] at l
    obtain ⟨t,q,chosen⟩ := tailChoice e l
    simp only [chooseLog,if_true]
    refine ⟨t,r.append q,scope.append (tailScope e),chosen,?_⟩
    apply Nat.le_of_ble_eq_true; rfl
  | @before pos anchor n ns more lt =>
    obtain ⟨nz,_,lo,hi⟩ := headBounds e c
    obtain ⟨u,r,scope,d⟩ := ahead e c it more (Nat.lt_trans lt lo)
    rw [if_pos lt] at d
    obtain ⟨t,q,chosen⟩ := clipChoice e d (Nat.lt_trans lo hi)
    simp only [chooseLog,nextStart,if_neg (Nat.ne_of_gt nz)]
    refine ⟨t,r.append q,scope.append ?_,chosen,?_⟩
    · split
      · exact clipScope e
      · exact (clipScope e).append (tailScope e)
    · split <;> apply Nat.le_of_ble_eq_true <;> rfl

end Quic.SegmentAdd.RISCV64
