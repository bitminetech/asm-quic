import Reference.QuicDeriveKeys

namespace Quic.NextRxKeys

structure Input where
  role : BitVec 64
  client : List UInt8
  server : List UInt8
  hp : List UInt8

def Valid (x : Input) :=
  (x.role = 0 ∨ x.role = 1) ∧ x.client.length = 32 ∧ x.server.length = 32 ∧ x.hp.length = 16

def peer (x : Input) := if x.role = 0 then x.server else x.client

def label : List UInt8 := [0x71,0x75,0x69,0x63,0x20,0x6b,0x75] -- quic ku

def request (x : Input) : Quic.ExpandLabel.Input := ⟨peer x,label,[],32⟩

def updated (x : Input) := Quic.ExpandLabel.reference (request x)

/-- A key update retains the current receive header protection key. -/
def reference (x : Input) : List UInt8 :=
  (Quic.DeriveKeys.reference (updated x)).take 32 ++ x.hp

end Quic.NextRxKeys
