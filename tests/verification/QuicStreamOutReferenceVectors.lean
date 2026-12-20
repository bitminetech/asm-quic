import Reference.QuicStreamOut

open Quic.StreamOut

private def view (mode : Nat) : QueueView :=
  ⟨fun link => if link = 8192 then ⟨9216,17⟩ else
    ⟨if mode = 1 then 8192 else 0, if mode = 2 then 0 else 1200⟩,
   fun i => UInt8.ofNat (31*i + 17)⟩

private def pair (i : Nat) : Quic.StreamOut.Range :=
  ⟨i*16,i*16+11⟩

private def ranges (ls : Losses) : List Nat :=
  (List.range 4).flatMap fun i => [(ls.slot i).first,(ls.slot i).stop]

private def csv (xs : List Nat) := String.intercalate "," (xs.map toString)

private def vector (id flags losses sent skip room mode : Nat) : IO Unit := do
  let stream := UInt64.ofNat id
  let position := UInt64.ofNat sent
  if hx : stream.toNat < 2^62 then
    if hr : room ≤ 1200 then
      if hs : position.toNat < 2^62 then
        let gate : Quic.MayElicit.Input :=
          ⟨if mode = 4 then 4 else 1,4,100,if 5 ≤ mode ∧ mode ≤ 7 then 100 else 1300,
            if mode = 6 then 10 else 8,if mode = 3 then 6 else UInt64.ofNat (skip%6),
            if mode = 7 then 8 else 0,1⟩
        let packet : Packet := fun i =>
          if 40 ≤ i ∧ i < 48 then Quic.AddRef.littleEndianByte gate.packetFlags.toBitVec (i-40)
          else if 48 ≤ i ∧ i < 56 then Quic.AddRef.littleEndianByte gate.referenceCount.toBitVec (i-48)
          else 0xa5
        let tx := if mode = 8 then sent-1 else if mode = 9 then sent+5 else 1300
        let conn := if mode = 10 then 3900 else if mode = 11 then 4003 else 6000
        let q : Source :=
          ⟨stream,0x1234abcd,UInt32.ofNat skip,0x4000,0x40000000,position,tx,4000,conn,
           16384,⟨8192,0,1217⟩,skip,room,hx,by decide,by decide,hs,hr⟩
        let ls : Losses := ⟨losses,pair⟩
        let s := reference q (view mode) (UInt64.ofNat flags) ls gate packet
        let bytes := (List.range 160).map fun i => (s.packet i).toNat
        let fields := [id,flags,losses,sent,skip,room,mode,tx,conn,s.flags.toNat,s.losses.count,
          s.sent,s.connSent,s.wire.length]
        let wire := if s.wire.isEmpty then [0] else s.wire.map UInt8.toNat
        IO.println ("{" ++ csv fields ++ ",{" ++ csv (ranges ls) ++ "},{" ++
          csv (ranges s.losses) ++ "},{" ++ csv wire ++ "},{" ++ csv bytes ++ "}},")
      else throw (IO.userError "offset")
    else throw (IO.userError "room")
  else throw (IO.userError "id")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for skip in List.range 8 do
    for room in [0,4,5,6,10,15,16,17,24,25,26,32,64,1200] do
      for flags in [0,16,32+128,512+2048,1024,4096,4096+256,5632+2048,5120+16] do
        vector 0 flags 0 (if flags = 160 then 1217 else 1200) skip room 0
  for n in [1,2,3,4] do
    for room in [5,6,15,16,17,31,32,33,48,64,80,1200] do
      for flags in [0,16,32+128,5120+16] do
        vector 63 flags n (if flags = 160 then 1217 else 64) 0 room 0
  for mode in List.range 12 do
    for flags in [16,5120+16,5632+2048] do
      for skip in List.range 8 do
        vector 64 flags (if skip % 2 = 0 then 0 else 2) 64 skip 128 mode
  for id in [0,63,64,16383,16384,2^30-1,2^30,2^62-1] do
    for flags in [16,32+128,5632+2048] do
      for room in [5,6,12,13,17,25,50] do
        vector id flags 0 1217 0 room 0
  IO.println "};"
