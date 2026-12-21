import Proofs.QuicConnTell
import Proofs.QuicStreamTellPublic
import Expected.QuicConnTellPublic

namespace Quic.ConnTell

variable (q : Request) (c : Cursor) (x : Stream) (xs : List Stream)

theorem planMask : plan q.mask c = plan q c := rfl

theorem callMask : call q.mask x.mask = (call q x).mask := rfl

theorem prepareMask : prepare c x.mask = (prepare c x).mask := rfl

theorem resultMask :
    StreamTell.reference (call q.mask x.mask) (prepare c x.mask) =
      (StreamTell.reference (call q x) (prepare c x)).mask :=
  (StreamTell.maskReference (call q x) (prepare c x)).symm

private theorem sizeMask (a : StreamTell.Request) (s : StreamTell.State) :
    (StreamTell.encoded a.mask s.mask).length = (StreamTell.encoded a s).length := by
  simp only [StreamTell.encoded,StreamTell.State.mask]
  induction s.actions with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,ih]
    rw [StreamTell.Notice.encode_length,StreamTell.Notice.encode_length,StreamTell.maskSize]

private theorem maskTwice (s : StreamTell.State) : s.mask.mask = s.mask := by
  have a : ∀ x : StreamTell.Segment, x.mask.mask = x.mask := by
    intro x
    simp [StreamTell.Segment.mask]
  have b : ∀ x : StreamTell.Notice, x.mask.mask = x.mask := by
    intro x
    cases x <;> simp [StreamTell.Notice.mask]
  simp only [StreamTell.State.mask,List.map_map,Function.comp_def,a,b]

theorem visitMask : (visit q.mask c (xs.map Stream.mask)).schedule = (visit q c xs).schedule := by
  induction xs generalizing c with
  | nil => rfl
  | cons y ys ih =>
    let out := StreamTell.reference (call q y) (prepare c y)
    have tail := ih (advance out)
    have a : advance out.mask = advance out := rfl
    simp only [Report.schedule,Prod.mk.injEq] at tail
    simp only [Report.schedule,List.map_cons,visit,resultMask,List.length_append,maskTwice]
    simp only [callMask,sizeMask,show advance (StreamTell.reference (call q y) (prepare c y)).mask = advance out from a,
      tail.1,tail.2.1,tail.2.2]
    rfl

theorem referenceMask :
    (reference q.mask c (xs.map Stream.mask)).schedule = (reference q c xs).schedule := by
  unfold reference
  rw [planMask]
  cases plan q c with
  | idle | silent => rfl
  | streams => exact visitMask q c xs
  | finish k => simp only [applyPlan,Report.schedule,closedSize]
  | connect =>
    have eq : (connected q.mask).length = (connected q).length := by
      simp [connected,Request.mask,StreamTell.Notice.le]
    have tail := visitMask q (announce c) xs
    simp only [Report.schedule,Prod.mk.injEq] at tail
    simp only [applyPlan,Report.schedule,List.length_append,eq,tail.1,tail.2.1,tail.2.2]

theorem sameSchedule {a b : Request} {ys zs : List Stream} (req : a.mask = b.mask)
    (inputs : ys.map Stream.mask = zs.map Stream.mask) :
    (reference a c ys).schedule = (reference b c zs).schedule := by
  rw [← referenceMask,← referenceMask b,req,inputs]

end Quic.ConnTell
