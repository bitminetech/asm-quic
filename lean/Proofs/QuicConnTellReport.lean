import Expected.QuicConnTellEffects
import Proofs.QuicConnTellScript

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


open Quic.StreamFree.Registered (written)
variable {calls : Calls p} {z : VisitLinks p} {n : Nat} {u : Bytes} {f : Address}

/-- Postcondition at the common zero-return label, before the frame is restored. -/
structure Reported (p : Profile) (b : Buffers) (calls : Calls p) (z : VisitLinks p)
    (m t : Bytes) (q : Request) (c : Cursor) (xs : List Stream) (tx : Nat → List Nat) (j : Plan) : Prop where
  arena : ArenaEffect p b calls z m t q c xs tx j
  cursor : readCursor b t = (applyPlan q c xs j).cursor
  bytes : byteRun t (b.actions.toNat+(24+c.count)) (applyPlan q c xs j).bytes
  keep : Kept p b m t c.count (applyPlan q c xs j).cursor.count

theorem Emission.flagsKeep (em : Emission b m t c.count n) (g : Geometry p b) (f : Address) :
    Kept p b m (written t (b.connection+72) f) c.count (c.count+n) := by
  intro v state _ head body
  have miss : ¬ ((b.connection+72).toNat ≤ v.toNat ∧ v.toNat < (b.connection+72).toNat+8) :=
    fun hit => state (submem (g.connRead (d := 72) (n := 8) (by decide) (by decide)) hit)
  exact (if_neg miss : written t (b.connection+72) f v.toNat = t v.toNat).trans
    (em.outside _ head (by omega))

theorem Reported.idle (cur : readCursor b m = c) : Reported p b calls z m m q c xs tx .idle :=
  ⟨by rw [ArenaEffect];exact fun _ _ => rfl,cur,by intro i hi;exact False.elim (Nat.not_lt_zero i hi),fun _ _ _ _ _ => rfl⟩

theorem Reported.silent (src : Walking b m q c [] xs tx) (g : Geometry p b) :
    Reported p b calls z m (written m (b.connection+72) (clearGone c).flags) q c xs tx .silent := by
  let v := (clearGone c).flags
  have eq := flagsView (m := m) (t := m) g (fun _ _ => rfl) v
  have dst := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have count : readLE (written m (b.connection+72) v) (b.actions.toNat+16) 8 = c.count := by
    have same := headerEq (m := m) (t := written m (b.connection+72) v) g (d := 16) (by decide)
      (sameWord g.list (g.headerRead (by decide)) (writeStateList g dst v))
    have value := congrArg Cursor.count src.cursor
    simp only [readCursor] at value
    exact same.trans value
  have after := cursorFlags (n := 0) g eq src.cursor count
  refine ⟨?_,?_,by intro i hi;exact False.elim (Nat.not_lt_zero i hi),?_⟩
  · rw [ArenaEffect];exact eq
  · exact after
  · intro a ha _ _ _
    have miss : ¬ ((b.connection+72).toNat ≤ a.toNat ∧ a.toNat < (b.connection+72).toNat+8) :=
      fun h => ha (submem dst h)
    exact if_neg miss

theorem Reported.finish (cur : readCursor b m = c) (g : Geometry p b)
    (data : ListReady b m c.count 48) (known : Bool) :
    Reported p b calls z m (closedMemory b m q c known) q c xs tx (.finish known) := by
  have exactBytes := data.exactClosing g q known
  have eq := exactBytes.frame.flagsView g (clearGone c).flags
  have run := exactBytes.withFlags g data (clearGone c).flags
  rw [data.position g] at run
  exact ⟨eq,cursorFlags g eq cur (exactBytes.frame.flagsCount g _),run,exactBytes.frame.flagsKeep g _⟩

theorem Reported.streams (walk : WalkResult p b calls z m t q c [] xs tx) :
    Reported p b calls z m t q c xs tx .streams := by
  obtain ⟨_,⟨last⟩⟩ := walk.last
  exact ⟨walk.edit,last.cursor,walk.bytes,walk.keep⟩

theorem Reported.connect (src : Walking b m q c [] xs tx) (g : Geometry p b)
    (data : ListReady b m c.count 216) (fit : 216 ≤ room q c)
    (walk : WalkResult p b calls z (openedMemory b m q c) t q (announce c) [] xs tx) :
    Reported p b calls z m t q c xs tx .connect := by
  have exactBytes := data.exactOpening g src.request src.key
  have run := exactBytes.withFlags g data (announce c).flags
  rw [data.position g] at run
  obtain ⟨_,⟨last⟩⟩ := walk.last
  have len : (announce c).count = c.count+(connected q).length := by rw [exactBytes.length];rfl
  have ok := src.valid.announced fit
  have size := (visitBound q (announce c) xs ok.aligned ok.peerLimit).count
  have cap : 24+(announce c).count ≤ b.capacity := by
    change 24+(c.count+216) ≤ _
    rw [← Nat.add_assoc];exact data.enough
  refine ⟨?_,last.cursor,?_,Kept.join (exactBytes.frame.flagsKeep g (announce c).flags)
    walk.keep (Nat.le_add_right _ _) (by change (announce c).count ≤ (visit q (announce c) xs).cursor.count;rw [size];exact Nat.le_add_right _ _)⟩
  · rw [ArenaEffect]
    exact ⟨_,exactBytes.frame.flagsView g (announce c).flags,walk.edit⟩
  · apply byteRun.append (walk.keep.prefix g run len cap)
    rw [Nat.add_assoc,Nat.add_assoc,← len]
    exact walk.bytes

end Quic.ConnTell.Registered
