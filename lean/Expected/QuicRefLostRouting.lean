import Expected.QuicRefLostContract

namespace Quic.RefLost.Registered
open Quic.Baseline

/-- Control-flow destinations for the sent-ring tag tests. A zero mask
    denotes stream data. Nonzero masks schedule a control frame. -/
inductive Route where
  | lookup (mask : Address)
  | crypto
  | advertise (mask : Address)
  | retire
  | ignore
  deriving DecidableEq

def route8 (tag : UInt8) : Route :=
  if tag = 8 then .lookup 1024 else .ignore

def route7 (tag : UInt8) : Route :=
  if tag = 7 then .lookup 512 else route8 tag

def route4 (tag : UInt8) : Route :=
  if tag = 4 then .lookup 4096 else route7 tag

def route9 (tag : UInt8) : Route :=
  if tag = 9 then .retire else route4 tag

def route6 (tag : UInt8) : Route :=
  if tag = 6 then .advertise 64 else route9 tag

def route5 (tag : UInt8) : Route :=
  if tag = 5 then .advertise 256 else route6 tag

def route3 (tag : UInt8) : Route :=
  if tag = 3 then .advertise 128 else route5 tag

def route1 (tag : UInt8) : Route :=
  if tag = 1 then .crypto else route3 tag

def route2 (tag : UInt8) : Route :=
  if tag = 2 then .lookup 0 else route1 tag

def route := route2

end Quic.RefLost.Registered
