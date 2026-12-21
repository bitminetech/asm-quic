import Proofs.QuicConnTellDetails

namespace Quic.ConnTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)

def identityWords (m : Bytes) (record : Address) (q : Request) :=
  written (written (written m (record+24) q.tag) (record+32) (q.role ^^^ 1)) (record+40) q.socket

def withAddress (b : Buffers) (m : Bytes) (record : Address) (q : Request) :=
  copiedBytes (socketMove b record) 32 (identityWords m record q)

def withKey (b : Buffers) (m : Bytes) (record : Address) (q : Request) :=
  copiedBytes (keyMove b record) q.key.length
    (written (withAddress b m record q) (record+80) (BitVec.ofNat 64 q.key.length))

def openingFields (b : Buffers) (m : Bytes) (record : Address) (q : Request) (c : Cursor) :=
  written (withKey b m record q) (b.connection+72) (announce c).flags

def closingFields (b : Buffers) (m : Bytes) (record : Address) (q : Request) (c : Cursor) :=
  written (written (written (written m (record+24) q.tag) (record+32) q.reason)
    (record+40) q.error) (b.connection+72) (clearGone c).flags

def openedMemory (b : Buffers) (m : Bytes) (q : Request) (c : Cursor) :=
  let record := actionRecord b c.count
  openingFields b (written (posted b m 3 c.count 216) (record+16) q.connection) record q c

def closedMemory (b : Buffers) (m : Bytes) (q : Request) (c : Cursor) (known : Bool) :=
  let record := actionRecord b c.count
  let action := posted b m (if known then 5 else 4) c.count 48
  closingFields b (if known then written action (record+16) q.connection else action) record q c

end Quic.ConnTell.Registered
