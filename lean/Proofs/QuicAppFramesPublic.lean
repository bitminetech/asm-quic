import Proofs.QuicAppFrames
import Proofs.QuicStreamOutPublic

namespace Quic.StreamOut

variable {s t : State}

theorem Same.clear (h : Same s t) (n : UInt64) : Same (s.clear n) (t.clear n) :=
  ⟨by simp only [State.clear,h.flags],h.losses,h.sent,h.conn,h.gate,h.packet,h.length⟩

theorem Same.control (h : Same s t) (q : Source) (c : Control) :
    Same (StreamOut.control q s c) (StreamOut.control q t c) := by
  simp only [StreamOut.control, State.has, State.room, h.flags, h.gate, h.length]
  split
  · exact h
  split
  · exact h.clear _
  split
  · refine ⟨(h.clear _).flags,h.losses,h.sent,h.conn,rfl,?_,?_⟩
    · intro i hi
      simp only [controlPacket,h.gate,StreamRef.packetByte,AddRef.append,h.packet i hi]
    · simp only [List.length_append,h.length]
  · exact h

theorem paired_reference (q : Source) (flags : UInt64) (ls : Losses) (g : MayElicit.Input)
    {v w : QueueView} {a b : Packet} (headers : v.metadata = w.metadata)
    (packet : ∀ i < 160, a i = b i) :
    Same (reference q v flags ls g a) (reference q w flags ls g b) := by
  have h : Same (initial q flags ls g a) (initial q flags ls g b) :=
    ⟨rfl,rfl,rfl,rfl,rfl,packet,rfl⟩
  have hc : Same (controls q (initial q flags ls g a)) (controls q (initial q flags ls g b)) :=
    ((h.control q .reset).control q .stop).control q .credit
  simp only [reference,State.has,hc.flags]
  split
  · exact hc
  · exact hc.resend q headers _

end Quic.StreamOut

namespace Quic.AppFrames

/-- Public fields agree while challenge and payload bytes may differ. -/
structure Same (s t : State) : Prop where
  flags : s.flags = t.flags
  pending : s.pending = t.pending
  conn : s.connSent = t.connSent
  gate : s.gate = t.gate
  packet : ∀ i < 160, s.packet i = t.packet i
  length : s.wire.length = t.wire.length
  changed : s.changed = t.changed

inductive SameEntry : Entry → Entry → Prop where
  | unassigned (i : UInt32) : SameEntry (.unassigned i) (.unassigned i)
  | assigned (q : StreamOut.Source) (f : UInt64) (ls : StreamOut.Losses)
      {v w : StreamOut.QueueView} (headers : v.metadata = w.metadata) :
      SameEntry (.assigned ⟨q,v,f,ls⟩) (.assigned ⟨q,w,f,ls⟩)

variable {s t : State} (q : Request) (secret : UInt64)

theorem Same.control (h : Same s t) (c : Control) :
    Same (AppFrames.control q s c) (AppFrames.control {q with challenge := secret} t c) := by
  have length : (c.encode q).length = (c.encode {q with challenge := secret}).length := by
    cases c <;> simp [Control.encode]
  have req : c.requested s = c.requested t := by simp only [Control.requested,h.flags,h.pending]
  simp only [AppFrames.control,req,State.room,h.pending,h.flags,h.gate,h.length]
  split
  · refine ⟨rfl,rfl,h.conn,?_,?_,?_,h.changed⟩
    · simp only [Control.gate,h.gate]
    · intro i hi
      simp only [Control.packet,Control.record,h.gate,AddRef.append,h.packet i hi]
    · simp only [List.length_append,h.length,length]
  · exact h

theorem Same.controls (h : Same s t) :
    Same (AppFrames.controls q s) (AppFrames.controls {q with challenge := secret} t) :=
  ((((h.control q secret .done).control q secret .response).control q secret .retire).control
    q secret .data).control q secret .streams

theorem Same.visit (h : Same s t) {x y : Entry} (pair : SameEntry x y) :
    Same (AppFrames.visit q s x) (AppFrames.visit {q with challenge := secret} t y) := by
  cases pair with
  | unassigned => exact h
  | @assigned src f ls v w headers =>
    let a : Stream := ⟨src,v,f,ls⟩
    let b : Stream := ⟨src,w,f,ls⟩
    have eq : source q s a = source {q with challenge := secret} t b := by
      simp only [source,State.room,a,b,h.conn,h.length]
    have same : StreamOut.Same (runStream q s a) (runStream {q with challenge := secret} t b) := by
      unfold runStream
      rw [eq,h.gate]
      exact StreamOut.paired_reference _ _ _ _ headers h.packet
    refine ⟨h.flags,h.pending,same.conn,same.gate,same.packet,?_,?_⟩
    · exact (List.length_append).trans ((congr (congrArg Nat.add h.length) same.length).trans
        List.length_append.symm)
    · funext i
      change (if i = src.slot then some (Update.mk (runStream q s a).flags
          (runStream q s a).losses (runStream q s a).sent) else s.changed i) =
        (if i = src.slot then some (Update.mk (runStream {q with challenge := secret} t b).flags
          (runStream {q with challenge := secret} t b).losses
          (runStream {q with challenge := secret} t b).sent) else t.changed i)
      rw [same.flags,same.losses,same.sent,h.changed]

inductive SameChain : List Entry → List Entry → Prop where
  | nil : SameChain [] []
  | cons {x y xs ys} (head : SameEntry x y) (rest : SameChain xs ys) :
      SameChain (x :: xs) (y :: ys)

theorem Same.chain (h : Same s t) {xs ys : List Entry} (pairs : SameChain xs ys) :
    Same (xs.foldl (AppFrames.visit q) s) (ys.foldl (AppFrames.visit {q with challenge := secret}) t) := by
  induction pairs generalizing s t with
  | nil => exact h
  | cons head _ ih => exact ih (h.visit q secret head)

theorem public_reference (flags : UInt64) (pending : Bool) (sent : Nat) (g : MayElicit.Input)
    {a b : StreamOut.Packet} {xs ys : List Entry} (packet : ∀ i < 160, a i = b i)
    (pairs : SameChain xs ys) :
    Same (reference q xs flags pending sent g a)
      (reference {q with challenge := secret} ys flags pending sent g b) := by
  have h : Same (initial flags pending sent g a) (initial flags pending sent g b) :=
    ⟨rfl,rfl,rfl,rfl,packet,rfl,rfl⟩
  exact (h.controls q secret).chain q secret pairs

end Quic.AppFrames
