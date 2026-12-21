import Reference.QuicPacketBuild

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
private def words (xs : List Nat) := String.intercalate "," (xs.map (fun n => toString n ++ "ULL"))

private def vector (space start mode dc token role : Nat) : IO Unit := do
  let key := mode % 2
  let pn := UInt64.ofNat (if mode = 24 then 2^62 - 1 else if mode = 0 then 0 else 0x1020304ffffff00 + mode)
  let code := UInt64.ofNat 16384
  let dest := (List.range dc).map fun i => UInt8.ofNat (31*(1480+112+i) + mode + 17)
  let retry := (List.range token).map fun i => UInt8.ofNat (31*(10240+i) + mode + 17)
  let closing := mode ≥ 24
  let phase : UInt64 := if closing then 3 else if mode = 19 then 1 else 2
  let flags : UInt64 := if closing then (if mode = 26 then 0 else if mode = 24 then 512 else 1536)
    else if mode = 13 ∨ mode = 15 then 16832 else if mode = 10 ∨ mode = 16 then 8192
    else if mode = 17 then 16384 else 0
  let hasStreams := mode = 14 ∨ mode = 15 ∨ mode = 18
  let retire := mode = 15 ∨ mode = 20
  let entries := if hasStreams then [Entry.assigned (stream true mode)] else []
  let app : Request := ⟨0,0,UInt64.ofNat (0x8070605040302010 + mode),0x100000000,
    0x40000000,16383,6000,16384,by decide,by decide,by decide,by decide⟩
  let n : Nat := if mode = 3 then 0 else if mode = 4 then 63 else if mode = 5 then 64
    else if mode = 6 then 65 else if mode = 7 then 127 else 8
  let len := if (3 ≤ mode ∧ mode ≤ 9) ∨ mode = 15 ∨ mode = 21 ∨ mode = 22 ∨ closing then n+96 else n
  let crypto := (List.range len).map fun i => UInt8.ofNat (31*(6144+i) + mode + 17)
  let ranges : List Quic.AckFrame.Interval := if mode < 3 ∨ mode = 14 ∨ mode = 15 ∨ mode = 17 ∨
      mode = 19 ∨ mode = 20 ∨ mode = 23 ∨ closing then
    [⟨⟨16384,by decide⟩,⟨16500,by decide⟩⟩,⟨⟨4,by decide⟩,⟨65,by decide⟩⟩] else []
  let sf : UInt64 := if mode = 0 ∨ mode = 15 ∨ closing then 18
    else if mode = 9 ∨ mode = 11 ∨ mode = 12 ∨ mode = 16 ∨ mode = 22 then 10 else 2
  let hs : UInt64 := if space = 1 then sf else if key = 1 then 2 else if key = 2 then 6 else 0
  let ap : UInt64 := if space = 2 then sf else if key = 3 then 2 else 0
  let ac : UInt64 := if mode = 0 ∨ mode = 23 then 0 else 1
  let deadline : UInt64 := if mode = 1 then 5000 else 5100
  let gate : Quic.MayElicit.Input :=
    ⟨if mode = 8 ∨ mode = 12 then 4 else 1,4,100,
     if mode = 9 ∨ mode = 11 ∨ mode = 21 then 100 else 1300,
     0,0,sf,1⟩
  if he : code.toNat < 2^62 then
    if hc : crypto.length < 2^48 then
      let q : Quic.FramesOut.Request :=
        ⟨start,space,phase,5000,3333,ranges,hs,ap,code,crypto,app,entries,he,hc⟩
      let initial : Quic.FramesOut.State :=
        ⟨Quic.AppFrames.initial flags (decide retire) 4000 gate (fun _ => 0),ac,deadline,UInt64.ofNat n⟩
      let input : Quic.PacketBuild.Request :=
        ⟨q,dest,0x8070605040302010,decide (role = 0),UInt64.ofNat key,retry,pn⟩
      let res := Quic.PacketBuild.reference input initial
      let t := res.frames
      let s := t.app
      let fields := [space,start,mode,dc,token,role,key,pn.toNat,phase.toNat,flags.toNat,if retire then 1 else 0,
        if hasStreams then 1 else 0,n,len,ranges.length,sf.toNat,hs.toNat,ap.toNat,ac.toNat,deadline.toNat,
        gate.sentCount.toNat,gate.congestionWindow.toNat,res.nextNumber.toNat,res.head.leading.length,res.head.gap,res.head.trailing.length]
      let changes := [s.flags.toNat,if s.pending then 1 else 0,s.connSent,s.wire.length,
        s.gate.spaceFlags.toNat,t.ackCount.toNat,t.ackAt.toNat,t.sent.toNat]
      let update := match s.changed 2 with
        | none => [16,0]
        | some u => [u.flags.toNat,u.sent]
      let wire := (res.head.leading ++ List.replicate res.head.gap 0 ++ res.head.trailing ++
        s.wire).map UInt8.toNat
      let bytes := (List.range 160).map fun i => (res.record i).toNat
      IO.println ("{" ++ words (fields ++ changes ++ update) ++ ",{" ++ csv wire ++ "},{" ++ csv bytes ++ "}},")
    else throw (IO.userError "CRYPTO size")
  else throw (IO.userError "error code")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for space in List.range 3 do
    for dc in [0,1,7,8,19,20] do
      for start in [0,1,2,3,4,5,6,7,1104] do
        for mode in [0,3,8,9,10,11,13,14,15,23,24,25,26] do
          vector space start mode dc (if space = 0 then 64 else 0) (mode % 2)
  for dc in [0,8,20] do
    for start in [0,1104] do
      let limit := 1161 - start - dc
      for token in [0,1,63,64,65,limit-2,limit-1,limit,limit+1,2048] do
        for mode in [3,9,23,24] do
          for role in [0,1] do
            vector 0 start mode dc token role
  IO.println "};"
