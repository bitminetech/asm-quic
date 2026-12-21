import Proofs.QuicConnTellARM64Issue
import Proofs.QuicConnTellReport

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


variable {z : VisitLinks os.profile} {j : NoticeSite} {m t : Bytes}
    {slots : List (Nat × Address)} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat} {top : StreamFree.Shape}
    {v : Arm64.State}


def traversal (b : Buffers) (q : Request) (c : Cursor) (xs : List Stream)
    (tx : Nat → List Nat) (top : StreamFree.Shape) : Script :=
  .seq (.steps (walkingLog b q c)) (.seq (.steps (rootLog b))
    (.seq (.traversal q c xs tx top) (.steps (endingLog b q (visit q c xs).cursor))))

theorem takeWalk (e : Loaded l a) (image : Images a z)
    (act : Active a s 268) (src : Walking a.b m q c [] xs tx)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (space : Space os.profile slots)
    (go : walking q c = true) :
    ∃ u dst, Segment a z (traversal a.b q.mask c (xs.map Stream.mask) tx (StreamFree.shape src.heap))
      (34+walkBudget tx 0 xs) s u ∧ Active a u 636 ∧ Installed os.profile a.b dst (bytes u.mem) slots ∧
      WalkResult os.profile a.b a.calls z m dst q c [] xs tx := by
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
    have len : (rootLog a.b).length ≤ 2 := by change 1 ≤ 2;decide
    have fin := Segment.steps (z := z) exit (endingScope e q _) (endingLength _ _ _)
    have load := Segment.steps (z := z) root (rootScope e) len
    have start := Segment.steps (z := z) gate (walkingScope e q c) (walkingLength _ _ _)
    exact (start.append (load.append (child.append fin))).weaken (by omega)
  · rw [mu];exact by'

end Quic.ConnTell.ARM64
