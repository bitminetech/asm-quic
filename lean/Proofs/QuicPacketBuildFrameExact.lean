import Proofs.QuicFramesOutAppExact
import Proofs.QuicPacketBuildFrameInput

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

variable {b : Buffers} {s z : State} {m t : Bytes} {p : Profile} {header payload : Nat → Prop}

set_option maxHeartbeats 600000
set_option maxRecDepth 40000

structure Exact (s z : State) : Prop extends Same s z where
  wire : s.app.wire = z.app.wire

theorem Exact.ack (h : Exact s z) (b : Buffers) (t m : Bytes) :
    Exact (FramesOut.ack (readRequest b t) s) (FramesOut.ack (readRequest b m) z) := by
  refine ⟨h.toSame.ack b _ _ _ _,?_⟩
  simp only [FramesOut.ack,readRequest,h.ackBytes b (wordAt t) (wordAt m) (byteView t) (byteView m)]
  split
  · exact h.wire
  · rfl

theorem Exact.closing (h : Exact s z) (b : Buffers) (t m : Bytes) :
    Exact (FramesOut.closing (readRequest b t) s) (FramesOut.closing (readRequest b m) z) := by
  refine ⟨h.toSame.closing b _ _ _ _,?_⟩
  simp only [FramesOut.closing,readRequest,h.app.flags,h.room b (wordAt t) (wordAt m) (byteView t) (byteView m)]
  split
  · change closeBytes _ _ = closeBytes _ _
    simp only [closeBytes,request]
  · exact h.wire

theorem Exact.ping (h : Exact s z) (b : Buffers) (t m : Bytes) :
    Exact (FramesOut.ping (readRequest b t) s) (FramesOut.ping (readRequest b m) z) := by
  refine ⟨h.toSame.ping b _ _ _ _,?_⟩
  simp only [FramesOut.ping,readRequest,h.app.gate,h.app.flags,h.room b (wordAt t) (wordAt m) (byteView t) (byteView m),
    show (request b (wordAt t) (byteView t)).space = b.space from rfl,
    show (request b (wordAt m) (byteView m)).space = b.space from rfl]
  split
  · exact h.wire
  · split
    · exact congrArg (· ++ [1]) h.wire
    · exact h.wire

private theorem vputSizeEq (i j : Nat) (eq : i = j) (a b) :
    Vput2.encode (UInt64.ofNat i) a = Vput2.encode (UInt64.ofNat j) b := by
  subst j
  rfl

theorem Exact.crypto (h : Exact s z)
    (eq : (readRequest b t).crypto = (readRequest b m).crypto) :
    Exact (FramesOut.crypto (readRequest b t) s) (FramesOut.crypto (readRequest b m) z) := by
  refine ⟨h.toSame.crypto b _ _ _ _,?_⟩
  have room : s.room (readRequest b t) = z.room (readRequest b m) := h.room b _ _ _ _
  have amountEq : amount (readRequest b t) s = amount (readRequest b m) z := h.amount b _ _ _ _
  unfold FramesOut.crypto
  split <;> split
  · next x y =>
    change s.app.wire ++ cryptoBytes (readRequest b t) s x.1 =
      z.app.wire ++ cryptoBytes (readRequest b m) z y.1
    have code : Vput.encode s.sent (by have := (readRequest b t).cryptoBound;omega) =
        Vput.encode z.sent (by have := (readRequest b m).cryptoBound;omega) := by
      congr 1
      exact h.sent
    have size : Vput2.encode (UInt64.ofNat (amount (readRequest b t) s))
        (by have := amountBound (readRequest b t) s;simp;omega) =
        Vput2.encode (UInt64.ofNat (amount (readRequest b m) z))
        (by have := amountBound (readRequest b m) z;simp;omega) := by
      exact vputSizeEq _ _ amountEq _ _
    simp only [cryptoBytes,code,size,h.wire,h.sent,eq,amountEq]
  · next x y => exact False.elim (y (by rw [← h.sent,← eq,← h.app.gate,← room];exact x))
  · next x y => exact False.elim (x (by rw [h.sent,eq,h.app.gate,room];exact y))
  · exact h.wire

theorem Exact.application (h : Exact s z) (g : Geometry p b)
    (loans : Loans b (wordAt m) header payload) (keep : ArenaStable b m t)
    (word : wordAt t (b.connection+2376) = wordAt m (b.connection+2376)) :
    Exact (FramesOut.application (readRequest b t) s) (FramesOut.application (readRequest b m) z) := by
  have room : s.room (readRequest b t) = z.room (readRequest b m) := h.room b _ _ _ _
  have req : appInput (readRequest b t) s = appInput (readRequest b m) z := by
    simp only [appInput,room,h.wire,
      show (readRequest b t).application = (readRequest b m).application by
        simp only [readRequest,request,word],
      show (readRequest b t).start = b.start from rfl,
      show (readRequest b m).start = b.start from rfl]
  have start : AppExact
      (AppFrames.initial s.app.flags s.app.pending s.app.connSent s.app.gate s.app.packet)
      (AppFrames.initial z.app.flags z.app.pending z.app.connSent z.app.gate z.app.packet) :=
    ⟨h.app.flags,h.app.pending,h.app.conn,h.app.gate,h.app.packet,rfl,rfl⟩
  have eq : AppExact (appResult b t s) (appResult b m z) := by
    let req' := appInput (readRequest b m) z
    have arena : req'.arena = b.q.arena := by simp only [req',appInput,readRequest,request]
    have walk := (start.start req').walk g loans keep req' arena b.slots (fun _ mem => mem)
    change AppExact
      (AppFrames.reference (appInput (readRequest b t) s)
        (b.slots.map (AppFrames.Registered.entry (view b (wordAt t) (byteView t))))
        s.app.flags s.app.pending s.app.connSent s.app.gate s.app.packet)
      (AppFrames.reference req'
        (b.slots.map (AppFrames.Registered.entry (view b (wordAt m) (byteView m))))
        z.app.flags z.app.pending z.app.connSent z.app.gate z.app.packet)
    rw [req]
    exact walk
  simp only [FramesOut.application,show (readRequest b t).space = b.space from rfl,
    show (readRequest b m).space = b.space from rfl,show (readRequest b t).phase = b.phase from rfl,
    show (readRequest b m).phase = b.phase from rfl]
  split
  · have wire := congr (congrArg (fun ws => List.append ws) h.wire) eq.wire
    exact ⟨⟨⟨eq.flags,eq.pending,eq.conn,eq.gate,eq.packet,congrArg List.length wire,eq.changed⟩,
      h.count,h.deadline,h.sent⟩,wire⟩
  · exact h

theorem Exact.run (h : Exact s z) (g : Geometry p b)
    (loans : Loans b (wordAt m) header payload) (keep : ArenaStable b m t)
    (word : wordAt t (b.connection+2376) = wordAt m (b.connection+2376))
    (eq : (readRequest b t).crypto = (readRequest b m).crypto) :
    Exact (reference (readRequest b t) s) (reference (readRequest b m) z) := by
  simp only [reference,show (readRequest b t).phase = b.phase from rfl,
    show (readRequest b m).phase = b.phase from rfl]
  split
  · exact h.closing b t m
  · exact (((h.ack b t m).crypto eq).application g loans keep word).ping b t m

end Quic.FramesOut.Registered
