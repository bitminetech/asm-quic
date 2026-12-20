import Reference.QuicStreamFrame

open Quic.StreamFrame

private def metadata (bad : Nat) (link : Nat) : Quic.StreamRead.Chunk :=
  if link = 8192 then ⟨9216,17⟩ else
  ⟨if bad = 1 then 8192 else 0, if bad = 2 then 0 else 1200⟩

private def payload (i : Nat) : UInt8 := UInt8.ofNat (31*i + 17)

private def vector (id offset skip room n fin mode : Nat) : IO Unit := do
  let stream := UInt64.ofNat id
  if hx : stream.toNat < 2^62 then
    if hr : room ≤ 1200 then
      let used := if mode = 3 then 6 else (skip % 6)
      let gate : Quic.MayElicit.Input :=
        ⟨if mode = 4 then 4 else 1,4,100,if mode ≥ 5 then 100 else 1300,
          if mode = 6 then 10 else 8,UInt64.ofNat used,if mode = 7 then 8 else 0,1⟩
      let req : Request :=
        ⟨stream,UInt64.ofNat offset,fin == 1,n,0x1234abcd,0x33445566,skip,room,16384,
         ⟨8192,offset,offset+1217⟩,gate,hx,hr⟩
      let result := reference req (metadata mode) payload
      let wire := match result with
        | .sent _ bytes => bytes
        | _ => [0]
      let packet := result.packet req (fun i =>
        if 40 ≤ i ∧ i < 48 then Quic.AddRef.littleEndianByte gate.packetFlags.toBitVec (i-40)
        else if 48 ≤ i ∧ i < 56 then Quic.AddRef.littleEndianByte gate.referenceCount.toBitVec (i-48)
        else 0xa5)
      let bytes := (List.range 160).map fun i => (packet i).toNat
      let fields := [id,offset,skip,room,n,fin,mode,result.status,result.report.1,result.report.2]
      IO.println ("{" ++ String.intercalate "," (fields.map toString) ++ ",{" ++
        String.intercalate "," (wire.map toString) ++ "},{" ++
        String.intercalate "," (bytes.map toString) ++ "}},")
    else throw (IO.userError "room")
  else throw (IO.userError "id")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for skip in List.range 8 do
    for room in [0,4,5,6,19,21,22,23,1200] do
      for n in [0,1,17,18,1400] do
        for fin in [0,1] do
          vector 0 0 skip room n fin 0
  let widths : List Nat := [0,63,64,16383,16384,2^30-1,2^30,2^48-1]
  let ids : List Nat := widths ++ [2^62-1]
  let offsets : List Nat := widths ++ [2^48]
  for id in ids do
    for offset in offsets do
      for room in [8,11,19,55] do
        vector id offset (room%8) room 35 1 0
  for mode in List.range 8 do
    for skip in List.range 8 do
      for n in [0,7,55] do
        vector 64 67 skip 64 n 1 mode
  IO.println "};"
