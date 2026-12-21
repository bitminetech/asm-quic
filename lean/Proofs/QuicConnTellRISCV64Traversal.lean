import Proofs.QuicConnTellRISCV64Issue
import Proofs.QuicConnTellReport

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


variable {z : VisitLinks .linuxRV} {j : NoticeSite} {m t : Bytes}
    {slots : List (Nat × Address)} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat} {top : StreamFree.Shape}
    {v : RAMMachine}


def traversal (b : Buffers) (q : Request) (c : Cursor) (xs : List Stream)
    (tx : Nat → List Nat) (top : StreamFree.Shape) : Script :=
  .seq (.steps (walkingLog b q c)) (.seq (.steps (rootLog b))
    (.seq (.traversal q c xs tx top) (.steps (endingLog b q (visit q c xs).cursor))))

theorem takeWalk (e : Loaded l a) (image : Images a z)
    (act : Active l a s 226) (src : Walking a.b m q c [] xs tx)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (space : Space .linuxRV slots)
    (go : walking q c = true) :
    ∃ u dst, Segment a z (traversal a.b q.mask c (xs.map Stream.mask) tx (StreamFree.shape src.heap))
      (34+walkBudget tx 0 xs) s u ∧ Active l a u 504 ∧ Installed .linuxRV a.b dst (bytes a u) slots ∧
      WalkResult .linuxRV a.b a.calls z m dst q c [] xs tx := by
  obtain ⟨v,gate,av,mv⟩ := walkingPath e act (bank.gates e.geometry src.request src.cursor)
  rw [walkingPC,if_pos go] at av
  rw [← mv] at bank
  obtain ⟨w,root,aw,pw,mw⟩ := rootStep e av (src.first e.geometry bank)
  rw [← mw] at bank
  obtain ⟨log,y,dst,path,ay,by',seen,bound,result⟩ :=
    walkLoop e image.lookup image.visit space.visit (Nat.le_refl 0) aw pw src bank
  obtain ⟨_,⟨last⟩⟩ := result.last
  obtain ⟨u,exit,au,mu⟩ := endingPath e ay (by'.gates e.geometry last.request last.cursor)
  rw [endingPC,afterWalking go] at au
  refine ⟨u,dst,?_,au,?_,result⟩
  · have child : Segment a z (.traversal q.mask c (xs.map Stream.mask) tx (StreamFree.shape src.heap))
        (walkBudget tx 0 xs) w y := by
      refine ⟨_,includeWalk path,?_,?_⟩
      · rw [Seen];exact ⟨log,seen,rfl⟩
      · erw [chargeWalk];exact bound
    have endEq : (visit q.mask c (xs.map Stream.mask)).cursor = (visit q c xs).cursor :=
      congrArg Prod.fst (visitMask q c xs)
    unfold traversal
    rw [endEq]
    have len : (rootLog a.b).length ≤ 2 := by change 2 ≤ 2;decide
    have fin := Segment.steps (z := z) exit (endingScope e q _) (endingLength _ _ _)
    have load := Segment.steps (z := z) root (rootScope e) len
    have start := Segment.steps (z := z) gate (walkingScope e q c) (walkingLength _ _ _)
    exact (start.append (load.append (child.append fin))).weaken (by omega)
  · rw [mu];exact by'

end Quic.ConnTell.RISCV64
