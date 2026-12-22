import Reference.QuicAction
import Reference.QuicRandom

namespace Quic.SendVN

structure Input where
  dcid : List UInt8
  scid : List UInt8
  route : List UInt8
  key : List UInt8
  counter : Quic.Random.Counter
  extent : Nat
  count : Nat

def packetSize (d s : Nat) := 11 + d + s

def actionSize (d s : Nat) := ((64 + packetSize d s + 7) / 8) * 8

def request (x : Input) : Quic.Action.Request :=
  ⟨1, actionSize x.dcid.length x.scid.length⟩

def Admitted (x : Input) :=
  x.dcid.length ≤ 20 ∧ x.scid.length ≤ 20 ∧ x.route.length = 40 ∧ x.key.length = 32 ∧
  24 + x.count ≤ x.extent ∧ x.count % 8 = 0

/-- The packet destination is the client's source ID. Version zero
marks negotiation and the only advertised version is one. -/
def packet (dcid scid : List UInt8) (random : UInt8) :=
  [random ||| 128,0,0,0,0,UInt8.ofNat scid.length] ++ scid ++
    [UInt8.ofNat dcid.length] ++ dcid ++ [0,0,0,1]

def word (n : Nat) := Quic.Random.little (BitVec.ofNat 64 n)

/-- The route consists of the socket word and the 32-byte address. -/
def action (x : Input) (random : UInt8) :=
  let body := packet x.dcid x.scid random
  word (request x).size ++ word 1 ++ x.route ++ word body.length ++ body ++
    List.replicate ((request x).size - (64 + body.length)) 0

structure Outcome where
  count : Nat
  counter : Quic.Random.Counter
  appended : List UInt8

def reference (x : Input) : Outcome :=
  match Quic.Action.append x.extent x.count (request x) with
  | none => ⟨x.count,x.counter,[]⟩
  | some result =>
    let (bytes,next) := Quic.Random.draw x.key x.counter 1
    ⟨result.count,next,action x (bytes.headD 0)⟩

end Quic.SendVN
