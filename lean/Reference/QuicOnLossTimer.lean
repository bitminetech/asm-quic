import Reference.QuicSetLossTimerRFC9002
import Reference.QuicCryptoUnacked
import Reference.QuicRingTidy
import Reference.QuicDetectLoss

namespace Quic.OnLossTimer
open Quic.SetLossTimer (Word Recovery Space unset)

/-- RFC 9002 §6.2.4 and Appendix A.9. A ties-to-first minimum uses packet
    space order Initial, Handshake, Application. NONE is not a deadline. -/
def earliest (atTime : Space → Word) : Option Space :=
  let i := atTime .initial
  let h := atTime .handshake
  let a := atTime .application
  if i = unset ∧ h = unset ∧ a = unset then none
  else if i.toNat ≤ h.toNat ∧ i.toNat ≤ a.toNat then some .initial
  else if h.toNat ≤ a.toNat then some .handshake
  else some .application

inductive Expiry where
  | loss (space : Space)
  | probe (space : Space)
  deriving DecidableEq

def antiDeadlock (handshakeFlags : Word) : Space :=
  if handshakeFlags.getLsbD 1 && !handshakeFlags.getLsbD 2 then .handshake else .initial

def expiry (r : Recovery) (handshakeFlags : Word) : Expiry :=
  match earliest (fun s => (r.space s).lossTime) with
  | some space => .loss space
  | none => .probe ((earliest (SetLossTimer.RFC9002.flightDeadline r)).getD
      (antiDeadlock handshakeFlags))

/-- Represent the count in a u64. Once a period exceeds the time
    representation, the timer child already returns the last finite deadline. -/
def increment (count : Word) : Word :=
  BitVec.ofNat 64 (min (count.toNat + 1) (2^64 - 1))

structure Probe where
  flags : Word
  sent : UInt64
  count : Word

def requestProbe (s : Space) (flags count : Word) (sent : UInt64)
    (occupied : List CryptoUnacked.Record) : Probe :=
  ⟨flags ||| 8,
   if s = .application then sent
   else CryptoUnacked.firstUnacked (UInt8.ofNat s.id.toNat) sent occupied,
   increment count⟩

/-- Only the retired prefix is released. Slots are indexed by their
    physical location in the ring after the detector has run. -/
def tidy (live : Nat → Bool) (capacity head count : Nat) :=
  (RingTidy.nextHead live capacity head count, RingTidy.nextCount live capacity head count)

def rearm (i : SetLossTimer.RFC9002.Inputs) := SetLossTimer.RFC9002.choose i

end Quic.OnLossTimer
