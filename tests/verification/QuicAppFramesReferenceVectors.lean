import Reference.QuicAppFrames

open Quic.AppFrames

private def stream (first : Bool) (mode : Nat) : Stream :=
  let i : UInt32 := if first then 2 else 0
  let n := if first then 11 else 19
  let id : UInt64 := if first then 64 else 3
  let q : Quic.StreamOut.Source :=
    ⟨id,0x1234abcd,i,0x4000,0x40000000,0,100,0,0,16384,
     ⟨8192 + i.toNat*256,0,n⟩,0,0,by unfold id; split <;> decide,by decide,by decide,by decide,by decide⟩
  let v : Quic.StreamOut.QueueView :=
    ⟨fun _ => ⟨0,n⟩,fun j => UInt8.ofNat (31*j + mode + 17)⟩
  ⟨q,v,if mode = 8 ∧ first then 2576 else 16,⟨0,fun _ => ⟨0,0⟩⟩⟩

private def csv (xs : List Nat) := String.intercalate "," (xs.map toString)

private def vector (flags skip room mode seq : Nat) (pending : Bool) : IO Unit := do
  let value := UInt64.ofNat seq
  if hs : value.toNat < 2^62 then
    if hr : room ≤ 1200 then
      let max := if mode = 6 then 4006 else if mode = 7 then 4016 else 6000
      let challenge := 0x8070605040302010 + mode
      let q : Request :=
        ⟨skip,room,UInt64.ofNat challenge,value,0x40000000,16383,max,16384,hr,hs,by decide,by decide⟩
      let g : Quic.MayElicit.Input :=
        ⟨if mode = 3 then 4 else 1,4,100,if mode = 4 ∨ mode = 5 then 100 else 1300,
         8,if mode = 2 then 6 else if mode = 9 then 5 else 0,if mode = 5 then 8 else 0,1⟩
      let packet : Quic.StreamOut.Packet := fun i =>
        if 40 ≤ i ∧ i < 48 then Quic.AddRef.littleEndianByte g.packetFlags.toBitVec (i-40)
        else if 48 ≤ i ∧ i < 56 then Quic.AddRef.littleEndianByte g.referenceCount.toBitVec (i-48)
        else 0xa5
      let first := stream true mode
      let last := stream false mode
      let es := if mode = 0 then [] else if mode = 1 then [Entry.unassigned 1] else
        [Entry.assigned first,.unassigned 1,.assigned last]
      let s := reference q es (UInt64.ofNat flags) pending 4000 g packet
      let fields := [flags,skip,room,mode,seq,if pending then 1 else 0,s.flags.toNat,
        if s.pending then 1 else 0,s.connSent,s.wire.length]
      let results := [first,last].flatMap fun st =>
        match s.changed st.source.slot with
        | none => [st.flags.toNat,0]
        | some u => [u.flags.toNat,u.sent]
      let wire := if s.wire.isEmpty then [0] else s.wire.map UInt8.toNat
      let bytes := (List.range 160).map fun i => (s.packet i).toNat
      IO.println ("{" ++ csv (fields ++ results) ++ ",{" ++ csv wire ++ "},{" ++ csv bytes ++ "}},")
    else throw (IO.userError "room")
  else throw (IO.userError "sequence")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for skip in List.range 8 do
    for room in [0,1,8,9,10,11,17,18,19,26,32,1200] do
      for flags in [0,64,128,256,16384,16768,16832,16833] do
        vector flags skip room 0 (2^62-1) (flags != 16768)
  for mode in List.range 10 do
    for skip in List.range 8 do
      for room in [0,1,6,9,13,31,45,1200] do
        vector (if skip % 2 = 0 then 16832 else 0) skip room mode 64 (skip % 3 = 0)
  for seq in [0,63,64,16383,16384,2^30-1,2^30,2^32-1,2^32,2^62-1] do
    for skip in List.range 8 do
      for mode in [0,2,5,7,9] do
        vector 0 skip 80 mode seq true
  IO.println "};"
