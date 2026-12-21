import Reference.QuicPacketBuild

namespace Quic.PacketBuild

set_option maxHeartbeats 900000

variable {i : Nat}

theorem appendPrefix (hi : i < 40) (before : StreamOut.Packet) (n : Nat) (ref : AddRef.FrameRef) :
    AddRef.append before n ref i = before i := by
  unfold AddRef.append AddRef.countOffset AddRef.slotOffset AddRef.refsOffset
  grind

namespace Stream
open Quic.StreamOut
variable {q : Source} {v : QueueView} {s t : StreamOut.State} {n off : Nat} {fin : Bool}
    {plan : StreamFrame.Plan}

theorem controlPrefix (hi : i < 40) (c : Control) :
    (StreamOut.control q s c).packet i = s.packet i := by
  unfold StreamOut.control
  split
  · rfl
  split
  · rfl
  split
  · simp only [controlPacket,if_neg (show ¬ (40 ≤ i ∧ i < 48) by omega),
      StreamRef.packetByte,appendPrefix hi]
  · rfl

theorem attemptPrefix (hi : i < 40) (ok : attempt q v s off n fin = some (t,plan)) :
    t.packet i = s.packet i := by
  unfold attempt at ok
  dsimp only at ok
  split at ok
  · cases ok
    simp only [StreamFrame.Result.packet,if_neg (show ¬ (40 ≤ i ∧ i < 48) by omega),appendPrefix hi]
  · contradiction

theorem freshPrefix (hi : i < 40) : (fresh q v s).packet i = s.packet i := by
  unfold fresh
  split
  · rfl
  split
  · rfl
  · next t' _ ok => exact attemptPrefix (t := t') hi ok

theorem finishPrefix (hi : i < 40) : (finish q v s).packet i = s.packet i := by
  unfold finish
  split
  · split
    · rfl
    · next t' _ ok => exact (freshPrefix hi).trans (attemptPrefix (t := t') hi ok)
  · exact freshPrefix hi

theorem resendPrefix (hi : i < 40) (remaining : Nat) :
    (resend q v s remaining).packet i = s.packet i := by
  induction remaining generalizing s with
  | zero =>
    rw [resend]
    split
    · exact finishPrefix hi
    · rfl
  | succ k ih =>
    rw [resend]
    split
    · exact finishPrefix hi
    dsimp only
    split
    · rfl
    · next t' _ ok =>
      split
      · exact attemptPrefix (t := t') hi ok
      · exact ih.trans (attemptPrefix (t := t') hi ok)

theorem streamPrefix (hi : i < 40) (q : Source) (v : QueueView) (flags : UInt64) (ls : Losses)
    (gate : MayElicit.Input) (pkt : Packet) :
    (StreamOut.reference q v flags ls gate pkt).packet i = pkt i := by
  unfold StreamOut.reference
  dsimp only
  split <;> simp only [resendPrefix hi,controls,controlPrefix hi,StreamOut.initial]

end Stream

theorem applicationPrefix (hi : i < 40) (q : AppFrames.Request) (entries : List AppFrames.Entry)
    (flags : UInt64) (pending : Bool) (sent : Nat) (gate : MayElicit.Input) (pkt : StreamOut.Packet) :
    (AppFrames.reference q entries flags pending sent gate pkt).packet i = pkt i := by
  have step (s : AppFrames.State) (c : AppFrames.Control) :
      (AppFrames.control q s c).packet i = s.packet i := by
    unfold AppFrames.control
    split
    · simp only [AppFrames.Control.packet,if_neg (show ¬ (40 ≤ i ∧ i < 48) by omega),appendPrefix hi,ite_self]
    · rfl
  have walk (s : AppFrames.State) :
      (entries.foldl (AppFrames.visit q) s).packet i = s.packet i := by
    induction entries generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih]
      cases x with
      | unassigned => rfl
      | assigned st => exact Stream.streamPrefix hi _ _ _ _ _ _
  simp only [AppFrames.reference,walk,AppFrames.controls,List.foldl_cons,List.foldl_nil,step,AppFrames.initial]

open Quic.FramesOut (ack crypto application ping closing marked)

theorem framePrefix (hi : i < 40) (q : FramesOut.Request) (s : FramesOut.State) :
    (FramesOut.reference q s).app.packet i = s.app.packet i := by
  have first (u : FramesOut.State) : (ack q u).app.packet i = u.app.packet i := by
    unfold ack
    dsimp only
    split <;> rfl
  have mark (g : MayElicit.Input) (pkt : StreamOut.Packet) : marked g pkt i = pkt i :=
    if_neg (by omega)
  have second (u : FramesOut.State) : (crypto q u).app.packet i = u.app.packet i := by
    unfold crypto
    split
    · simp only [mark,appendPrefix hi]
    · rfl
  have third (u : FramesOut.State) : (application q u).app.packet i = u.app.packet i := by
    unfold application
    split
    · exact applicationPrefix hi _ _ _ _ _ _ _
    · rfl
  have last (u : FramesOut.State) : (ping q u).app.packet i = u.app.packet i := by
    unfold ping
    split
    · rfl
    split
    · exact mark _ _
    · rfl
  unfold FramesOut.reference
  split
  · unfold closing
    split <;> rfl
  · rw [last,third,second,first]

theorem payloadSlot (q : Request) (s : FramesOut.State) (lo : 16 ≤ i) (hi : i < 24) :
    (reference q s).frames.app.packet i = 0 := by
  have eq : (reference q s).frames.app.packet i = packet q (header q) i := by
    unfold reference
    dsimp only
    split
    · exact framePrefix (by omega) _ _
    · rfl
  rw [eq,packet]
  grind

end Quic.PacketBuild
