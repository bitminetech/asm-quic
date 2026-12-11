import Std

namespace Quic.Reference.AppPending

abbrev Word := BitVec 64
def noSlot : Word := -1
def flag (word : Word) (bit : Nat) : Bool := word.getLsbD bit

structure Connection where
  state : Word
  keys : Word
  flags : Word
  retire : Word
  sent : Word
  limit : Word

structure Stream where
  id : Word
  flags : Word
  lost : Word
  sent : Word
  written : Word
  limit : Word

def established (c : Connection) : Bool :=
  c.state == 2 && flag c.keys 1 && !flag c.keys 2

def control (c : Connection) : Bool :=
  c.retire != noSlot || [6, 7, 8, 13, 14].any (flag c.flags)

def streamControl (s : Stream) : Bool := flag s.flags 9 || flag s.flags 10
def retransmit (s : Stream) : Bool := s.lost.extractLsb' 0 8 != 0
def finWanted (s : Stream) : Bool := flag s.flags 4 && !flag s.flags 5
def newBytes (c : Connection) (s : Stream) : Bool :=
  s.sent < s.written && s.sent < s.limit && c.sent < c.limit

def ready (c : Connection) (s : Stream) : Bool :=
  s.id != noSlot &&
    (streamControl s || (flag s.flags 12 && !flag s.flags 8) ||
      (!flag s.flags 11 &&
        (retransmit s || newBytes c s ||
          (s.sent == s.written && (flag s.flags 7 || finWanted s)))))

def piggyback (s : Stream) : Bool :=
  s.id != noSlot &&
    (streamControl s || flag s.flags 12 || flag s.flags 7 || retransmit s ||
      s.sent < s.written || finWanted s)

def pending (c : Connection) (streams : List Stream) (mode : Word) : Bool :=
  if mode == 0 then control c || streams.any piggyback
  else established c && (control c || streams.any (ready c))

end Quic.Reference.AppPending
