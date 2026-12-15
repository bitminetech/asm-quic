import Expected.QuicCheckEventImages
import Reference.QuicCheckEvent

namespace Quic.CheckEvent

inductive Gate where
  | room | size | aligned | fits | k1 | k2 | k3 | k4 | k5 | k6 | k7 | datagram | count | payload | dial | peer | openSize | write | length | closeSize | code | badCode
  deriving DecidableEq

inductive Exit where
  | unknown | addr24 | addr32 | opened | written | closed | good | bad
  deriving DecidableEq

inductive Plan where
  | finish (e : Exit)
  | step (g : Gate) (next : Plan)
  deriving DecidableEq

def Exit.value (f : Fields) : Exit → Word
  | .bad | .unknown => 0
  | .addr24 => CheckAddr.word (f 24) (f 32)
  | .addr32 => CheckAddr.word (f 32) (f 40)
  | _ => 1

def Plan.value (f : Fields) : Plan → Word
  | .finish e => e.value f
  | .step _ more => more.value f

def Plan.depth : Plan → Nat
  | .finish _ => 0
  | .step _ more => more.depth + 1


def planBadCode (_r : Nat) (f : Fields) : Plan :=
  .step .badCode (if (f 24).toNat < 2^62 then .finish .good else .finish .bad)

def planCode (r : Nat) (f : Fields) : Plan :=
  .step .code (if (f 0).toNat = 32 then planBadCode r f else .finish .bad)

def planCloseSize (_r : Nat) (f : Fields) : Plan :=
  .step .closeSize (if (f 0).toNat = 24 then .finish .closed else .finish .bad)

def planLength (_r : Nat) (f : Fields) : Plan :=
  .step .length (if (f 24).toNat ≤ (f 0).toNat - 32 then .finish .written else .finish .bad)

def planWrite (r : Nat) (f : Fields) : Plan :=
  .step .write (if 32 ≤ (f 0).toNat then planLength r f else .finish .bad)

def planOpenSize (_r : Nat) (f : Fields) : Plan :=
  .step .openSize (if (f 0).toNat = 32 then .finish .opened else .finish .bad)

def planPeer (_r : Nat) (f : Fields) : Plan :=
  .step .peer (if (f 64).toNat ≤ 48 then .finish .addr32 else .finish .bad)

def planDial (r : Nat) (f : Fields) : Plan :=
  .step .dial (if (f 0).toNat = 120 then planPeer r f else .finish .bad)

def planPayload (_r : Nat) (f : Fields) : Plan :=
  .step .payload (if 64 + (f 56).toNat ≤ (f 0).toNat then .finish .addr24 else .finish .bad)

def planCount (r : Nat) (f : Fields) : Plan :=
  .step .count (if (f 56).toNat < 65536 then planPayload r f else .finish .bad)

def planDatagram (r : Nat) (f : Fields) : Plan :=
  .step .datagram (if 64 ≤ (f 0).toNat then planCount r f else .finish .bad)

def planK7 (r : Nat) (f : Fields) : Plan :=
  .step .k7 (if (f 8).toNat = 7 then planCode r f else .finish .unknown)

def planK6 (r : Nat) (f : Fields) : Plan :=
  .step .k6 (if (f 8).toNat = 6 then planCode r f else planK7 r f)

def planK5 (r : Nat) (f : Fields) : Plan :=
  .step .k5 (if (f 8).toNat = 5 then planCloseSize r f else planK6 r f)

def planK4 (r : Nat) (f : Fields) : Plan :=
  .step .k4 (if (f 8).toNat = 4 then planWrite r f else planK5 r f)

def planK3 (r : Nat) (f : Fields) : Plan :=
  .step .k3 (if (f 8).toNat = 3 then planOpenSize r f else planK4 r f)

def planK2 (r : Nat) (f : Fields) : Plan :=
  .step .k2 (if (f 8).toNat = 2 then planDial r f else planK3 r f)

def planK1 (r : Nat) (f : Fields) : Plan :=
  .step .k1 (if (f 8).toNat = 1 then planDatagram r f else planK2 r f)

def planFits (r : Nat) (f : Fields) : Plan :=
  .step .fits (if (f 0).toNat ≤ r then planK1 r f else .finish .bad)

def planAligned (r : Nat) (f : Fields) : Plan :=
  .step .aligned (if (f 0).toNat % 8 = 0 then planFits r f else .finish .bad)

def planSize (r : Nat) (f : Fields) : Plan :=
  .step .size (if 16 ≤ (f 0).toNat then planAligned r f else .finish .bad)

def planRoom (r : Nat) (f : Fields) : Plan :=
  .step .room (if 16 ≤ r then planSize r f else .finish .bad)

end Quic.CheckEvent
