import Reference.QuicFrameAck
import Reference.QuicOnAckBatch

open Quic.OnAck

private def varint (n i : Nat) : List UInt8 :=
  let k := max (if n < 64 then 0 else if n < 2^14 then 1 else if n < 2^30 then 2 else 3) (i%4)
  let width := 2^k
  (List.range width).map fun j =>
    UInt8.ofNat (n / 256^(width-j-1) % 256 + (if j = 0 then 64*k else 0))

private def sample (mode start n : Nat) (ecn : Bool) : List UInt8 :=
  let full := mode ≥ 20
  let extra := if full then (if ecn then 747 else 749) else if mode < 6 then mode%3 else 1
  let high := if full then 2*extra else start + (if mode = 6 then 6 else 5)
  let delay := if full then 1 else [0,63,2^44-1,2^44,2^62-1,2500][n%6]!
  let count := if mode = 7 then 2^62-1 else extra
  let first := if mode = 8 then high+1 else if full then 0 else n%2
  let gap := if mode = 9 then 2^62-1 else 0
  let len := if mode = 10 then 2^62-1 else 0
  let fields := [high,delay,count,first] ++ (List.replicate extra [gap,len]).flatten ++
    (if ecn then (if full then [0,0,0] else [0,129,2^62-1]) else [])
  let packet := fields.zipIdx.flatMap fun (value,j) =>
    varint value (if full then 0 else n+j)
  if mode = 21 then packet.dropLast
  else if mode = 22 then packet ++ List.replicate (1504 - packet.length) 0x1f
  else if mode = 23 then packet.take (n%packet.length)
  else if mode ≥ 11 && mode ≤ 16 then packet.take ((n*6+mode-11)%packet.length)
  else if mode < 20 then packet ++ [0x42,0x43,0x44] else packet

private def word (n : Nat) := BitVec.ofNat 64 n
private def bit (b : Bool) := if b then 1 else 0
private def csv (xs : List Nat) := String.intercalate "," (xs.map (fun n => toString n ++ "ULL"))
private def noneTime := Quic.DetectLoss.timerNone
private def encode (v : Option Nat) := v.getD noneTime
private def conn := 1480
private def base := 8208
private def cap := 8
private def hist := 10256

private def emitCase (i : Nat) : IO Unit := do
  let mode := i%24
  let sp := i/24%3
  let n := i/72
  let first := (i+n)%16
  let ecn := (n+mode)%2 == 1
  let exponent := if mode ≥ 20 || n%3 = 1 then 20 else (n+mode)%21
  let start := if mode ≥ 20 then 0 else [0,2^32+11,2^62-7,0][n%4]!
  let nextPN := if mode ≥ 20 then 1500 else start+6
  let now := 100000 + n*873
  let wire := sample mode start n ecn
  let parsed := Quic.FrameAck.reference wire sp ecn nextPN exponent
  let (cursor,err,spans,delay) : Nat × Nat × List Range × Nat := match parsed with
    | .truncated => (0,7,[],0)
    | .protocolViolation used => (first+used,10,[],0)
    | .frameEncoding used => (first+used,7,[],0)
    | .ack used req => (first+used,0,req.ranges.map
        (fun (r : Quic.FrameAck.Range) => Range.mk r.smallest r.largest),req.delay)
  let ack : Ack := ⟨sp,spans,word delay⟩
  let head := (i+3*n)%cap
  let role := n%2
  let confirmed := n/2%2 == 1
  let idle := n/4%2 == 1
  let flags := 8*bit confirmed + 262144*bit idle + (if n%3 = 0 then 32 else 0)
  let rx := if n%5 = 1 then 200 else 4096
  let history : List Retained := (List.range 6).map fun k =>
    let q := if k = 3 && n%2 == 0 then (sp+1)%3 else sp
    let sent := if n%4 == 0 then now-500 else if n%4 == 1 then now-1000+200*k
      else if n%4 == 2 then now-95000+18000*k else now-6000+1000*k
    let prior := (k == 5 && n%3 == 2) || (k == 0 && mode == 15)
    ⟨⟨q,start+k,sent,prior⟩, k == 5 && n%3 != 1 || k == 2 && n%4 == 2⟩
  let ring := (history.take 5).map fun h =>
    SentPacket.mk ⟨h.row.space,h.row.number,h.row.timeSent,true,!h.nonEliciting⟩
      (if h.row.number == start+1 then 1200 else 980)
  let count := if mode == 1 || mode == 5 || mode == 15 then 0 else ring.length
  let live := (ring.take count).filter fun s => !(mode == 8 && s.packet.number == start)
  let largest := fun j => if j == 1 && n%7 == 2 then some 0
    else if j == sp && mode == 15 then some start else none
  let eliciting := fun j => (live.filter fun s => s.packet.ackEliciting && s.packet.space == j).length
  let last := fun j => word (encode (((live.filter fun s =>
    s.packet.ackEliciting && s.packet.space == j).getLast?).map (·.packet.timeSent)))
  let estimate : Quic.RTTSample.Estimator :=
    if n%3 == 0 then ⟨0,-1,333000,166500,-1⟩ else ⟨2000,1300,2100,480,1⟩
  let window : Quic.CCAcked.CongestionState :=
    ⟨12000,if n%3 == 1 then 10000 else -1,if n%7 == 6 then word (now-150) else 0⟩
  let before : State := ⟨largest,live,history.map Retained.row,(live.map (·.bytes)).sum,
    eliciting,fun _ => none,estimate,window,1600,n%6,role == 1,confirmed,idle⟩
  let result := process before now ack history
  let after := result.state
  let timer := if result.effects.contains .retime then
      (scheduled after 2 (word flags) (word rx) 1200 (word now) last).toNat else 12345
  let tidy := result.effects.contains (.detectLoss sp)
  let still := fun ix => match (ring.take count)[(ix+cap-head)%cap]? with
    | none => false
    | some s => after.sent.contains s
  let next := if tidy then Quic.RingTidy.nextHead still cap head count else head
  let left := if tidy then Quic.RingTidy.nextCount still cap head count else count
  let fixed := fun (d v : Nat) => (d,v,v)
  let change := fun (d a b : Nat) => (conn+d,a,b)
  let referenced := fun s : SentPacket => s.packet.space == 2 && s.packet.ackEliciting && n%2 == 0
  let resend := result.effects.any fun e => match e with
    | .removeLost s => referenced s
    | _ => false
  let fields := [fixed 0 12288,fixed 208 now,fixed 912 conn,fixed 920 1,fixed 928 4000,fixed 936 0,
    fixed 944 8192,fixed 952 4096,fixed 960 4096,fixed 8192 11,fixed 10240 11,
    fixed conn (2^32+1),fixed (conn+8) 2,fixed (conn+16) role,change 72 flags (flags + 128*bit resend),
    fixed (conn+2088) exponent,fixed (conn+2096) 1600,fixed (conn+2192) base,fixed (conn+2200) cap,
    change 2208 head next,change 2216 count left,change 2224 before.bytesInFlight after.bytesInFlight,
    change 2232 window.window.toNat after.congestion.window.toNat,
    change 2240 window.threshold.toNat after.congestion.threshold.toNat,
    change 2248 window.recovery.toNat after.congestion.recovery.toNat,
    change 2256 estimate.latest.toNat after.rtt.latest.toNat,
    change 2264 estimate.minimum.toNat after.rtt.minimum.toNat,
    change 2272 estimate.smoothed.toNat after.rtt.smoothed.toNat,
    change 2280 estimate.variance.toNat after.rtt.variance.toNat,
    change 2288 estimate.first.toNat after.rtt.first.toNat,
    change 2296 before.ptoCount after.ptoCount,change 2304 12345 timer,
    fixed (conn+2352) rx,fixed (conn+2360) 1200,fixed (base+128*cap) hist,
    fixed (base+128*cap+8) 8,fixed (base+128*cap+16) history.length]
  let spaces := (List.range 3).flatMap fun j =>
    let d := 344 + 496*j
    [fixed (conn+d+8) nextPN,change (d+16) (encode (largest j)) (encode (after.largestAcked j)),
     change (d+56) noneTime (Quic.DetectLoss.encodeLossTime (after.lossTime j)),
     fixed (conn+d+64) (last j).toNat,change (d+488) (eliciting j) (after.ackElicitingInFlight j)]
  let records := (ring.take count).zipIdx.flatMap fun (s,k) =>
    let d := base+128*((head+k)%cap)
    let info := 2^32*bit (referenced s) + s.bytes + 65536*s.packet.space + 2^24*(4+2*bit s.packet.ackEliciting)
    [fixed d s.packet.number,fixed (d+8) s.packet.timeSent,
      (d+16,info+2^24*bit (live.contains s),info+2^24*bit (after.sent.contains s))] ++
      (if referenced s then [fixed (d+24) 3,fixed (d+32) 0] else [])
  let rows := (history.zip after.history).zipIdx.flatMap fun ((h,out),k) =>
    let d := hist+24*k
    let bits := h.row.space + 8*bit h.nonEliciting
    [fixed d h.row.number,fixed (d+8) h.row.timeSent,
     (d+16,bits+4*bit h.row.acknowledged,bits+4*bit out.acknowledged)]
  let data := fields ++ spaces ++ records ++ rows
  let pairs := ack.ranges.flatMap fun r => [r.smallest,r.largest]
  let arr := fun (xs : List Nat) => "{" ++ csv (if xs.isEmpty then [0] else xs) ++ "}"
  IO.println ("{" ++ arr [conn,sp,2+bit ecn,first,first+wire.length] ++ "," ++
    csv [cursor,err,delay,ack.ranges.length] ++ ",(const u64[])" ++ arr pairs ++
    ",(const u8[])" ++ arr (wire.map UInt8.toNat) ++ "," ++ toString data.length ++ ",{" ++
    String.intercalate "," (data.map fun (d,a,b) => "{" ++ csv [d,a,b] ++ "}") ++ "}},")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for i in [:2304] do emitCase i
  IO.println "};"
