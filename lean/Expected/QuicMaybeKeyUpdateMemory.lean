import Expected.QuicKeyUpdateMemory
import Reference.QuicMaybeKeyUpdate

namespace Quic.MaybeKeyUpdate
open Quic.HkdfExtract (Addr within)
open Quic.ExpandLabel (Reader Span)
open Quic.CrxTouches.Registered (read64)
open Quic.KeyUpdate (Args input read phase writable)

def gate (conn st : Addr) (m : Reader) : Gate :=
  ⟨read64 m (conn+8),read64 m (conn+72),read64 m (conn+2008),read64 m (st+200),
    read64 m (conn+2016),read64 m (conn+1352),read64 m (conn+2024)⟩

def clock (conn st : Addr) (m : Reader) : Clock :=
  ⟨read64 m (conn+1344),read64 m (st+208),read64 m (conn+2272),
    read64 m (conn+2280),read64 m (conn+2096),read64 m (conn+2296)⟩

structure Bounds (lo : Addr) (n : Nat) (conn st : Addr) : Prop where
  connection : Span lo n conn 2520
  state : Span lo n st 216
  separate : ∀ a, within conn 2520 a → ¬within st 216 a
  connAlign : conn.toNat % 8 = 0
  stateAlign : st.toNat % 8 = 0

def timerWrites (conn a : Addr) := within (conn+2008) 8 a ∨ within (conn+2024) 8 a

structure Timer (lo : Addr) (n : Nat) (conn st : Addr) (m t : Reader) : Prop where
  first : read64 t (conn+2024) = (clockUpdate (clock conn st m)).phaseFirst
  untilEq : read64 t (conn+2008) = (clockUpdate (clock conn st m)).previousUntil
  frame : ∀ a, ¬within lo n a → ¬timerWrites conn a → t a = m a

structure Applied (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (r : Change) : Prop where
  client : read p 1832 32 t = r.keys.client
  server : read p 1864 32 t = r.keys.server
  previous : read p 1944 48 t = r.keys.previous
  rx : read p 1608 48 t = r.keys.rx
  tx : read p 1656 48 t = r.keys.tx
  nextRx : read p 1896 48 t = r.keys.nextRx
  toggled : phase p t = r.keys.phase
  firstPN : read64 t (p.conn+2000) = r.keys.packetNumber
  sent : read64 t (p.conn+2016) = r.keys.sent
  first : read64 t (p.conn+2024) = r.timing.phaseFirst
  untilEq : read64 t (p.conn+2008) = r.timing.previousUntil
  frame : ∀ a, ¬within lo n a → ¬writable p a → ¬timerWrites p.conn a → t a = m a

def Post (lo : Addr) (n : Nat) (p : Args) (st : Addr) (m t : Reader) :=
  match reference (gate p.conn st m) (clock p.conn st m) (input p m) with
  | none => Quic.KeyUpdate.Outside lo n m t
  | some r => Applied lo n p m t r

end Quic.MaybeKeyUpdate
