import Expected.QuicAppPending

namespace Quic.AppPending.Model
open Quic.Reference.AppPending
open Quic.Expected.AppPending

def controlMask (c : Connection) : Bool :=
  c.flags &&& 0x61c0 != 0 || c.retire != noSlot

def finMask (s : Stream) : Bool := s.flags &&& 0x30 == 0x10

def streamDecision (mode : Word) (c : Connection) (s : Stream) : Bool :=
  if s.id == noSlot then false
  else if s.flags &&& 0x600 != 0 then true
  else if mode == 0 then
    if s.flags &&& 0x1080 != 0 then true
    else if (s.lost.truncate 8) != 0 then true
    else if s.sent < s.written then true
    else finMask s
  else if s.flags &&& 0x1000 != 0 && s.flags &&& 0x100 == 0 then true
  else if s.flags &&& 0x800 != 0 then false
  else if (s.lost.truncate 8) != 0 then true
  else if s.sent == s.written then s.flags &&& 0x80 != 0 || finMask s
  else if s.written < s.sent then false
  else if s.limit ≤ s.sent then false
  else c.sent < c.limit

def walk (mem : ByteMemory) (table mode : Word) (c : Connection) : Nat → Word → Bool
  | 0, _ => false
  | fuel + 1, index =>
    if index == noSlot then false
    else
      let slot := slotAddress table index
      streamDecision mode c (stream mem slot) ||
        walk mem table mode c fuel (read64 mem (slot + 24))

def run (mem : ByteMemory) (state offset mode output : Word) (bound : Nat) :
    Word × ByteMemory :=
  let addr := connectionAddress mem state offset
  let c := connection mem addr
  let m := read64 mem mode
  let pending :=
    if m != 0 && (c.state != 2 || c.keys &&& 6 != 2) then false
    else if controlMask c then true
    else walk mem (tableAddress mem state) m c bound (read64 mem (addr + 2184))
  (0, write64 mem output (if pending then 1 else 0))

end Quic.AppPending.Model
